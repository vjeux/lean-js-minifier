import Executable.Memory

/-!
# `read`

The rule for a system call that reads from a descriptor into memory, beside those of Rattle's model for `write` and `exit_group` (`X86Demo/ProofInfra/Proofs/Calls.lean` there).
-/

namespace X86.User.Linux

variable {ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat} {Q : UserRegs → View interface State → Prop} {u : UserRegs}
  {v : View interface State} {pins : List Pin} {S : Scope} {fd start count : U64}

abbrev readRow : Signature := ⟨.read, .wide, [Signature.fd .readable, .outReceived 2, .long], .always, [], .reads⟩

/-- The buffer that Linux fills. -/
def room (start count : U64) : Buffer := ⟨start, count.toNat, .write⟩

def filling (start count : U64) : Marshalled := ⟨.output count.toNat, some (outAtLeast [room start count] (min · count.toNat)), some count.toNat⟩

def readArgs (fd start count : U64) : List Marshalled := [lentWord fd, filling start count, lentWord count]

/-- Nothing is known of the file, so nothing is promised of what is read. -/
theorem unwatched_read {x : State} (f : x.Inherits i fd.toNat) (found : x.Has i fd.toNat) {args ask} :
    readRow.onTable i x [fd, start, count] args ask = readingSignals i fd.toNat x (x.recordRoom args) ask := by
  simp [Signature.onTable, FdUse.around, keepingPromises, Signature.fdPromises, Signature.transferPromises, Signature.fd, Param.fdRefusal, State.notFound, FdNeed.refusal, FdInfo.lacks,
    Param.goodFd, State.goodFd, Signature.success, FdUse.closesOne, argNat, f.1, f.2, beq_eq_false_iff_ne.1 found, Signature.onFiles, FdUse.placing, fileUses, FileUse.reads, FileUse.writes,
    FileUse.moving, FileUse.onBody, FileUse.atStart, Answered.number, Answered.word]

theorem marshal_read : marshalArg [fd, start, count] (Param.outReceived 2, start) = .ret (filling start count) := by
  simp only [marshalArg, Param.isNull, Param.nullable, Bool.false_and]
  rfl

theorem pin_room (low : start.toNat ≤ taskSize) : pinOutputs (readArgs fd start count) = .ask (.pinLoose (room start count)) fun _ => .ret () := by
  show Linux.forM (fun x => void (pinData x)) [room start count] = _
  simp only [Linux.forM, void, pinData, demandUserStart, room, (leb_iff ..).2 low]
  rfl

theorem send_read {x : State} (low : start.toNat ≤ taskSize) (f : x.Inherits i fd.toNat) (found : x.Has i fd.toNat) (free : x.freedUnder (room start count) = []) :
    (readRow.invoke i x [fd, start, count] (fun _ => true) (marshalArg [fd, start, count])).bind (syscallReturn i u) =
      .ask (.pinLoose (room start count)) fun _ => .ask (.unpin (·.kind == .write)) fun _ =>
        (readingSignals i fd.toNat x (x.recordRoom (readArgs fd start count)) (drainThenSend i readRow anyResult (readArgs fd start count))).bind fun a => syscallReturn i u a.result := by
  simp only [Signature.invoke, unwatched_read f found]
  have args : mapM (marshalArg [fd, start, count]) (readRow.params.zip [fd, start, count]) = .ret (readArgs fd start count) := rfl
  rw [args]
  have none : (outputs (readArgs fd start count)).flatMap x.freedUnder = [] := by
    show [room start count].flatMap x.freedUnder = []
    simp [free]
  simp only [bind, KernelProg.bind, fillingFreed, none, List.isEmpty_nil, ite_true, pin_room low]
  have quiet (a : SyscallReply) : (Option.filter (readRow.mayRaise [fd, start, count]) a.signal).toList = [] := by
    cases a.signal <;> rfl
  simp only [quiet]
  have allowed : (fun result => readRow.admits [fd, start, count] (readArgs fd start count) (fun _ => true) result || Result.wide.refusable && isRefusal
      (if (([Signature.fd FdNeed.readable, Param.outReceived 2, Param.long].zip [fd, start, count]).any fun y => x.unreached (Param.buffer [fd, start, count] y.snd y.fst)) = true then
        EFAULT :: x.refusals else x.refusals) result) = anyResult := by
    funext result
    have : readRow.admits [fd, start, count] (readArgs fd start count) (fun _ => true) result = true := rfl
    rw [this, Bool.true_or]; rfl
  rw [allowed]
  refine congrArg (KernelProg.ask _) (funext fun _ => ?_)
  refine congrArg (KernelProg.ask _) (funext fun _ => ?_)
  rw [KernelProg.bind_assoc]
  rfl

/-- What can come back: some bytes for the buffer, no more than fit, and at least as many as the result says. Linux can write more than that, also when it fails. -/
structure Got (size : Nat) (a : SyscallReply) (bytes : List Byte) : Prop where
  outputs : a.outputs = [bytes]
  fits : bytes.length ≤ size
  result : isErrno a.result = true ∨ a.result.toNat ≤ bytes.length

theorem fits_got (a : SyscallReply) : wellFormedReply anyResult (readArgs fd start count) a = true ↔ ∃ bytes, Got count.toNat a bytes := by
  obtain ⟨result, outputs, signal⟩ := a
  have shape : wellFormedReply anyResult (readArgs fd start count) ⟨result, outputs, signal⟩ =
      (Nat.beq 1 outputs.length && ((([outAtLeast [room start count] (min · count.toNat)] : List OutBuffer).zip outputs).all fun x => x.1.fits result x.2) && (isErrno result || result.toNat ≤ᵇ count.toNat && true)) := rfl
  rw [shape]
  match outputs with
  | [] => exact ⟨nofun, fun ⟨_, h⟩ => nomatch h.outputs⟩
  | _ :: _ :: _ => exact ⟨nofun, fun ⟨_, h⟩ => nomatch h.outputs⟩
  | [bytes] =>
    have one : (([outAtLeast [room start count] (min · count.toNat)] : List OutBuffer).zip [bytes]).all (fun x => x.1.fits result x.2) =
        (bytes.length ≤ᵇ count.toNat + 0 && (isErrno result || min result.toNat count.toNat ≤ᵇ bytes.length) && true && true && true) := rfl
    rw [one]
    simp only [List.length_singleton, Nat.beq_refl, Bool.true_and, Bool.and_true, Nat.add_zero, Bool.and_eq_true, Bool.or_eq_true, leb_iff]
    constructor
    · rintro ⟨⟨short, least⟩, most⟩
      refine ⟨bytes, rfl, short, ?_⟩
      rcases most with e | most
      · exact .inl e
      rcases least with e | least
      · exact .inl e
      refine .inr ?_
      show result.toNat ≤ bytes.length
      omega
    · rintro ⟨_, ⟨⟨⟩, short, all⟩⟩
      replace all : isErrno result = true ∨ result.toNat ≤ bytes.length := all
      exact ⟨⟨short, all.imp id fun h => by omega⟩, all.imp id fun h => by omega⟩

abbrev readRequest (fd start count : U64) : Request := .syscall .read ((readArgs fd start count).map (·.arg)) false

theorem unread {x : State} (plain : x.Plain i) {r : Reading} (own : r.thread = i) : setReading i [] (setReading i [r] x) = x := by
  have none := plain.unread
  have : setReading i [] (setReading i [r] x) = { x with readings := [] } := by
    simp [setReading, none, own]
  rw [this, ← none]

/-- What Linux does with a reply while it notes that the thread reads: one that fits is taken, and the note is gone. Nothing else is asked of it, for nobody knows what the file is. -/
theorem admits_got {x : State} (plain : x.Plain i) {r : Reading} (own : r.thread = i) (same : r.fd = fd.toNat ∧ r.table = x.fds) {hidden : Bool} {a : SyscallReply} {z : State} :
    ((admitIf (wellFormedReply anyResult (readArgs fd start count)) a (setReading i [r] x)).bind (orRefusal (fun a y =>
      admitIf (fun a => ((y.readings.find? (·.thread == i)).getD r).fits y a || hidden || y.dying || y.refuses a.result) a (setReading i [] y)) a)) = some z ↔
      (∃ bytes, Got count.toNat a bytes) ∧ x = z := by
  have kind : r.kind (setReading i [r] x) = none := by
    have := (plain.inherited r.fd).1
    unfold Reading.kind
    rw [own, same.2]
    exact this
  have found : ((setReading i [r] x).readings.find? (·.thread == i)).getD r = r := by simp [setReading, own]
  have fits : r.fits (setReading i [r] x) a = true := by simp [Reading.fits, kind]
  rw [← fits_got (fd := fd) (start := start)]
  cases h : wellFormedReply anyResult (readArgs fd start count) a with
  | false => simp [admitIf, h]
  | true =>
    have back := unread plain own
    simp only [admitIf, h, ↓reduceIte, Option.bind_some, orRefusal, found, fits, Bool.true_or, back, Option.some_or, Option.some.injEq, true_and]

theorem stored {a : SyscallReply} {bytes : List Byte} (got : a.outputs = [bytes]) {otherwise : M SyscallReply} {g : SyscallReply → State → Option State} :
    KernelProg.interpret (onReply g) (unmarshal (readArgs fd start count) otherwise (some a)) = unmarshal (readArgs fd start count) unmodelled (some a) := by
  obtain ⟨result, outputs, signal⟩ := a
  cases got
  rfl

/-- The request, and every reply to it. -/
theorem took_wp {k : SyscallReply → M UserRegs} {P : SyscallReply → View interface State → Prop} (plain : v.kernel.Plain i) (granted : v.Intact S.linux pins)
    (x : Exchange W goal i (readRequest fd start count) (fun a => ∃ bytes, Got count.toNat a bytes) v P)
    (rest : ∀ a, (∃ bytes, Got count.toNat a bytes) → P a (v.answered i (readRequest fd start count) a) →
      KernelProgWp f S.linux W goal i Q ((unmarshal (readArgs fd start count) unmodelled (some a)).bind k) pins (v.answered i (readRequest fd start count) a)) :
    KernelProgWp f S.linux W goal i Q ((readingSignals i fd.toNat v.kernel (v.kernel.recordRoom (readArgs fd start count)) (drainThenSend i readRow anyResult (readArgs fd start count))).bind k) pins v := by
  refine ⟨⟨granted, id⟩, ?_⟩
  simp only [drainThenSend, getModifyState, request, bind, KernelProg.bind, KernelProg.interpret, atRequest, onReply, plain.singleThreaded, plain.stores.1, sendAndReceive,
    Bool.not_false, Bool.and_true, ↓reduceIte, Result.interruptible, Bool.not_true, Bool.false_eq_true]
  have alone : expose i v.kernel = v.kernel := if_pos (beq_iff_eq.2 plain.single)
  refine ⟨⟨alone.symm ▸ granted, fun h => alone.symm ▸ h⟩, ?_⟩
  simp only [alone, plain.uncut, Bool.false_eq_true, ↓reduceIte, askOr, askWorld, request, awaitReply, bind, KernelProg.bind, KernelProg.interpret, atRequest, onReply]
  generalize reading : ({ thread := i, fd := fd.toNat, table := v.kernel.fds, room := v.kernel.recordRoom (readArgs fd start count), taken := [] } : Reading) = r
  have own : r.thread = i := reading ▸ rfl
  have same : r.fd = fd.toNat ∧ r.table = v.kernel.fds := reading ▸ ⟨rfl, rfl⟩
  have current : View.Current S.linux i v → switchTo i (setReading i [r] v.kernel) = setReading i [r] v.kernel := switchTo_kept rfl rfl rfl
  refine ⟨⟨x.asked, granted, current⟩, plain.calm, fun w after => ⟨x.due w after, fun due => ?_, fun a z _ fitting replies => ?_⟩⟩
  · have ⟨a, fitting, _, replies⟩ := x.offered w after due
    exact ⟨a, _, _, (admits_got plain own same).2 ⟨fitting, rfl⟩, replies⟩
  · obtain ⟨fits, rfl⟩ := (admits_got plain own same).1 fitting
    obtain ⟨allowed, next⟩ := x.answered a fits ⟨_, _, after, replies⟩
    refine ⟨⟨allowed, granted, fun _ => switchTo_alone plain.stores.2⟩, ?_⟩
    obtain ⟨bytes, got⟩ := id fits
    have goes := rest a fits next
    rw [← stored got.outputs] at goes
    exact goes

/-- The buffer while the kernel holds it, with any bytes in it: Linux stores what it read there. -/
theorem fill_wp {k : Unit → M UserRegs} {old bytes : List Byte} (held : PointsTo v.kernel.space f v.mem .write start.toNat old) (size : old.length = count.toNat) (short : bytes.length ≤ count.toNat)
    (granted : v.Intact S.linux pins)
    (rest : KernelProgWp f S.linux W goal i Q (k ()) pins { v with mem := v.kernel.space.store v.mem start.toNat bytes }) :
    KernelProgWp f S.linux W goal i Q ((scatter bytes [room start count]).bind k) pins v := by
  have all : bytes.take (room start count).size = bytes := List.take_of_length_le short
  have part : PointsTo v.kernel.space f v.mem .write start.toNat (old.take bytes.length) := held.take _
  have length : (old.take bytes.length).length = bytes.length := List.length_take_of_le (by omega)
  simp only [scatter, all, bind, KernelProg.bind, pure]
  refine ⟨?_, ?_, ?_⟩
  · have := grants_one (S := S) part
    rw [length] at this
    exact this
  · have := part.writes
    rw [length] at this
    rw [View.loc, Buffer.loc_eq]
    exact this
  · have same : (v.loc S.linux (.forStore start bytes)).zip bytes = (v.kernel.space.loc .write start.toNat bytes.length).zip bytes := by
      rw [View.loc, Buffer.loc_eq]; rfl
    have goes : KernelProgWp f S.linux W goal i Q (k ()) pins { v with mem := v.mem.write ((v.loc S.linux (.forStore start bytes)).zip bytes) } := by
      rw [same]; exact rest
    exact goes

theorem read_wp (t : Transfer u.gpr 0#64 fd start count) (plain : v.kernel.Plain i) (passes : (v.kernel.task i).seccomp.Passes .read) (found : v.kernel.Has i fd.toNat) {old : List Byte}
    (held : PointsTo v.kernel.space f v.mem .write start.toNat old) (size : old.length = count.toNat) (free : v.kernel.freedUnder (room start count) = [])
    (x : Exchange W goal i (readRequest fd start count) (fun a => ∃ bytes, Got count.toNat a bytes) v fun a after =>
        ∀ bytes, Got count.toNat a bytes → Resumed Q (returned u a.result) { after with mem := v.kernel.space.store v.mem start.toNat bytes }) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine systemCall_wp t.rax passes rfl ?_
  obtain ⟨number, rfl, rfl, rfl, low⟩ := t
  rw [dispatch, callNumber, number]
  have good : v.kernel.bufferMustFault ((Param.outReceived 2).buffer [Param.int.truncate (u.gpr.get .rdi), (Param.outReceived 2).truncate (u.gpr.get .rsi), u.gpr.get .rdx]
      ((Param.outReceived 2).truncate (u.gpr.get .rsi))) = false := by
    have := refuses_held held
    rw [size] at this
    exact this
  refine toWord_wp (perform_wp (use := .outReceived 2) good ?_)
  erw [send_read low (plain.inherited _) found free]
  have granted : v.Grants S.linux [room (u.gpr.get .rsi) (u.gpr.get .rdx)] := by
    have := grants_one (S := S) held
    rw [size] at this
    exact this
  refine ⟨granted, fun _ _ => ?_⟩
  have kept : v.Intact S.linux [{ (room (u.gpr.get .rsi) (u.gpr.get .rdx)).pin v.kernel.space with loose := true }] := granted.pin (pins := []) rfl
  refine took_wp plain kept x fun a got next => ?_
  obtain ⟨bytes, got⟩ := got
  have shape : unmarshal (readArgs (Param.int.truncate (u.gpr.get .rdi)) (u.gpr.get .rsi) (u.gpr.get .rdx)) unmodelled (some a) =
      (scatter bytes [room (u.gpr.get .rsi) (u.gpr.get .rdx)]).bind fun _ => .ret a := by
    obtain ⟨result, outputs, signal⟩ := a
    cases got.outputs
    rfl
  rw [shape, KernelProg.bind_assoc]
  refine fill_wp held size got.fits kept ?_
  exact finish_wp plain kept (next bytes got)

end X86.User.Linux
