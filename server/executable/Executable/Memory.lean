import Executable.Logic

/-!
# Single bytes in memory, comparisons and jumps

Rules for the instructions that a program needs which reads and writes texts, one byte at a time. A byte is in one place, so nothing of an access can be torn.
-/

namespace X86.User.WpEnv

open X86.Insn

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs} {g src base : Gpr}

/-- `[base + start]` -/
def place (base : Gpr) (start : U64) : Address := ⟨.ds, .regs (some base) none, start, .b64⟩

/-- `movzx g, byte [base + start]` -/
def loadByte (g base : Gpr) (start : U64) : Instr := .move (.extend .unsigned .b64 g .b8 (.mem (place base start)))

/-- `mov byte [base + start], src` -/
def storeByte (base : Gpr) (start : U64) (src : Gpr) : Instr := .move (.mov .b8 (.mem (place base start) (.reg (.low src))))

/-- `cmp g, v` -/
def compareWith (g : Gpr) (v : U64) : Instr := .arithmetic (.cmp .b64 (.reg (.low g) (.imm v)))

/-- `cmp g, src` -/
def compare (g src : Gpr) : Instr := .arithmetic (.cmp .b64 (.reg (.low g) (.reg (.low src))))

/-- `jmp offset` -/
def jumpBy (offset : U64) : Instr := .branch (.jmp .b64 offset)

theorem Runs.place {la : U64} {kind : AccessKind} {b : Byte} {Q} (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat [b]) (low : la.toNat < 2 ^ 47)
    (k : ∀ p, s.space.lookup kind la.toNat = some p → x.mem.get p = b → s.footprint.allows kind p → Q [p] r x) : s.Runs (Sem.locate .ds la 1 kind) r x Q := by
  have span : Span la 1 := ⟨by omega, by omega⟩
  have ⟨p, found, value, allowed⟩ := held.head
  have flat : Names r .ds la 1 la := .flat (by
    have := o.user.data
    simp [Segmentation.longModeBase, nullDataSegments] at this ⊢) span
  refine .bind (.done (o.linearAligned flat span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  rw [Physical.locate, show min 1 (pageBytes - la.toNat % pageBytes) = 1 by unfold pageBytes; omega, if_pos (by rfl), Physical.locateLines,
    if_pos (leb_iff.2 (by unfold lineBytes; omega))]
  exact .lift (.bind (.translate plain low found restarts (k p found value allowed)))

theorem one_byte (b : Byte) : Bits.ofBytes (8 * 1) [b] = b := by
  simp [Bits.ofBytes, Bits.ofLanes, Bits.ofList]

theorem lane_zero (b : Byte) : Bits.lane b 8 0 = b := by
  simp [Bits.lane, Bits.slice, Bits.zext]

/-- One byte is never torn. -/
theorem whole {cpu} {p : PAddr} : Physical.tears cpu .ordinary p 1 = .ret false := by
  have : Physical.within 8 p 1 = true := leb_iff.2 (by omega)
  simp [Physical.tears, Physical.tearing, this]
  rfl

theorem Runs.loadOne {p : PAddr} {la : Nat} {b : Byte} {Q} (found : s.space.lookup .read la = some p) (value : x.mem.get p = b) (fixed : s.footprint.stable p)
    (k : Q b r x) : s.Runs (Sem.load 8 [p]) r x Q := by
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.load, Physical.split]
  dsimp only [List.headD_cons, List.length_cons, List.length_nil]
  rw [whole]
  refine ⟨trivial, .inl ⟨fun a inside => ?_, fun seen same => ?_⟩⟩
  · cases List.mem_singleton.1 inside
    exact ⟨_, found⟩
  have : b = 0#8 ||| Bits.zext 8 (seen.read (8 * [p].length) [p]) <<< 0 := by
    rw [← value, ← same p fixed]
    simp only [Contents.read, Bits.zext, List.map_cons, List.map_nil, List.length_singleton]
    rw [one_byte]
    simp
  rwa [this] at k

theorem Runs.storeOne {p : PAddr} {la : Nat} {b : Byte} {Q} (found : s.space.lookup .write la = some p) (own : s.footprint.writable p)
    (k : Q () r { x with mem := s.space.store x.mem la [b] }) : s.Runs (Sem.store [p] b) r x Q := by
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.store, Physical.split]
  dsimp only [List.headD_cons, List.length_cons, List.length_nil]
  rw [whole]
  refine ⟨fun a inside => ?_, fun a inside => ?_, ?_⟩
  · have e : a = p := by simpa [Loc.place, Bytes.loc] using inside
    exact ⟨_, e ▸ found⟩
  · have e : a = p := by simpa [Loc.place, Bytes.loc] using inside
    exact e ▸ own
  have : s.space.store x.mem la [b] = x.mem.write (Loc.place [p] b) := by
    rw [AddressSpace.store, List.length_singleton, AddressSpace.loc_succ found]
    simp [AddressSpace.loc, Loc.place, lane_zero]
  rwa [this] at k

theorem address {base : Gpr} {start : U64} {env} : effectiveAddress (place base start) env r = .ret (r.gpr.get base + start, r) := by
  simp [effectiveAddress, place, AddrOrigin.value, bind, pure, Sem.regs, Prog.bind, Bits.zext, Size16Up.bits]

/-! ## Comparisons -/

theorem borrow (a b : U64) : Bits.msb ((~~~a &&& b) ||| ((~~~a ||| b) &&& (a - b))) = true ↔ a.toNat < b.toNat := by
  have diff : a - b = a + ~~~b + BitVec.setWidth 64 (BitVec.ofBool true) := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]; rfl
  have top : (a - b).getLsbD 63 = (a.getLsbD 63 ^^ ((~~~b).getLsbD 63 ^^ BitVec.carry 63 a (~~~b) true)) := by
    rw [diff, BitVec.getLsbD_add_add_bool (by decide)]
  have below : (a.toNat < b.toNat) ↔ BitVec.carry 64 a (~~~b) true = false := by
    have := BitVec.ult_eq_not_carry a b
    rw [BitVec.ult, Bool.eq_not] at this
    simp only [Bits.toNat]
    constructor
    · intro h; simpa [h] using this.symm
    · intro h; rw [h] at this; simpa using this
  have step : BitVec.carry 64 a (~~~b) true = (a.getLsbD 63).atLeastTwo ((~~~b).getLsbD 63) (BitVec.carry 63 a (~~~b) true) := BitVec.carry_succ 63 a (~~~b) true
  rw [below, step]
  have shape : Bits.msb ((~~~a &&& b) ||| ((~~~a ||| b) &&& (a - b))) = ((!a.getLsbD 63 && b.getLsbD 63) || ((!a.getLsbD 63 || b.getLsbD 63) && (a - b).getLsbD 63)) := by
    simp [Bits.msb, Bits.bit]
  rw [shape, top]
  have other : (~~~b).getLsbD 63 = !b.getLsbD 63 := by simp
  rw [other]
  cases a.getLsbD 63 <;> cases b.getLsbD 63 <;> cases BitVec.carry 63 a (~~~b) true <;> decide

theorem equal (a b : U64) : (a - b == 0#64) = true ↔ a = b := by
  rw [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

/-! ## Instructions -/

variable {Q : IntRegs → Contents → Prop}

theorem Computes.loadByte {la start : U64} {b : Byte} (plain : Plain x.saved.user) (restarts : s.Restarts x) (at_ : a.gpr.get base + start = la)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat [b]) (low : la.toNat < 2 ^ 47) (k : Q (a.set g (b.zext 64)) x.mem) : s.Computes (loadByte g base start) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done address ?_)))))
  rw [show r.gpr.get base + start = la from at_]
  refine .place o plain restarts held low fun p found value allowed => ?_
  refine .loadOne found value allowed ?_
  exact .bind (.done rfl (.done rfl ⟨rfl, _, rfl, k⟩))

theorem Computes.storeByte {la start : U64} {old b : Byte} (plain : Plain x.saved.user) (restarts : s.Restarts x) (at_ : a.gpr.get base + start = la) (value : (a.gpr.get src).zext 8 = b)
    (held : PointsTo s.space s.footprint x.mem .write la.toNat [old]) (low : la.toNat < 2 ^ 47) (k : Q a (s.space.store x.mem la.toNat [b])) :
    s.Computes (storeByte base start src) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.done rfl (.done rfl (.bind (.bind (.done address ?_))))))))
  rw [show r.gpr.get base + start = la from at_]
  refine .place o plain restarts held low fun p found _ allowed => ?_
  subst value
  refine .storeOne (b := Bits.zext 8 (r.gpr.get src)) found allowed.2 ?_
  exact ⟨rfl, _, rfl, k⟩

theorem Computes.compareWith {v : U64} (k : ∀ f, (f.zf = true ↔ a.gpr.get g = v) → (f.cf = true ↔ (a.gpr.get g).toNat < v.toNat) → Q { a with flags := f } x.mem) :
    s.Computes (compareWith g v) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ (equal _ _) (borrow _ _)⟩

theorem Computes.compare (k : ∀ f, (f.zf = true ↔ a.gpr.get g = a.gpr.get src) → (f.cf = true ↔ (a.gpr.get g).toNat < (a.gpr.get src).toNat) → Q { a with flags := f } x.mem) :
    s.Computes (compare g src) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ (equal _ _) (borrow _ _)⟩

theorem Computes.jumpBy {offset : U64} (low : (a.rip + offset).toNat < 2 ^ 47) (k : Q { a with rip := a.rip + offset } x.mem) : s.Computes (jumpBy offset) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  exact .jump (target := r.rip + offset) o low ⟨rfl, _, rfl, k⟩

end X86.User.WpEnv
