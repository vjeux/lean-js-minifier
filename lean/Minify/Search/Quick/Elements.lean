/-!
# A quick evaluator: the elements of typed arrays

What the bytes of an ArrayBuffer say, and how a number is written into them (ECMA-262 §25.1.3.15 to §25.1.3.17). The byte that counts least comes first, as in every
engine.
-/

namespace Minify.Search.Quick

/-- Modulo 2³², as the operators on bits do it. -/
def toUint32 (x : Float) : UInt32 :=
  if x.isNaN || x.isInf then 0
  else
    let t := if x < 0 then x.ceil else x.floor
    let m := t - 4294967296 * (t / 4294967296).floor
    m.toUInt32

/-- The types of a typed array's elements. -/
inductive ElementType where
  | int8 | uint8 | uint8Clamped | int16 | uint16 | int32 | uint32 | float32 | float64 | bigInt64 | bigUint64
deriving BEq, Repr, Inhabited

/-- A Number, or a BigInt. -/
inductive Element where
  | num (x : Float)
  | big (n : Int)
deriving Inhabited

namespace ElementType

def all : List ElementType := [.int8, .uint8, .uint8Clamped, .int16, .uint16, .int32, .uint32, .float32, .float64, .bigInt64, .bigUint64]

/-- The name of the constructor. -/
def name : ElementType → String
  | .int8 => "Int8Array"
  | .uint8 => "Uint8Array"
  | .uint8Clamped => "Uint8ClampedArray"
  | .int16 => "Int16Array"
  | .uint16 => "Uint16Array"
  | .int32 => "Int32Array"
  | .uint32 => "Uint32Array"
  | .float32 => "Float32Array"
  | .float64 => "Float64Array"
  | .bigInt64 => "BigInt64Array"
  | .bigUint64 => "BigUint64Array"

/-- How many bytes an element has. -/
def size : ElementType → Nat
  | .int8 | .uint8 | .uint8Clamped => 1
  | .int16 | .uint16 => 2
  | .int32 | .uint32 | .float32 => 4
  | .float64 | .bigInt64 | .bigUint64 => 8

def isBig : ElementType → Bool
  | .bigInt64 | .bigUint64 => true
  | _ => false

def isSigned : ElementType → Bool
  | .int8 | .int16 | .int32 | .bigInt64 => true
  | _ => false

/-- The element that begins at a byte. -/
def read (t : ElementType) (bytes : ByteArray) (at_ : Nat) : Element :=
  let bits := (List.range t.size).foldr (fun i (n : UInt64) => n <<< 8 ||| (bytes.get! (at_ + i)).toUInt64) 0
  let n : Int := if t.isSigned && bits.toNat ≥ 2 ^ (8 * t.size - 1) then bits.toNat - (2 ^ (8 * t.size) : Nat) else bits.toNat
  match t with
  | .float32 => .num (Float32.ofBits bits.toUInt32).toFloat
  | .float64 => .num (Float.ofBits bits)
  | .bigInt64 | .bigUint64 => .big n
  | _ => .num (Float.ofInt n)

/-- Between 0 and 255, and to the even one of two that are equally near. -/
def clamped (x : Float) : UInt64 :=
  if !(x > 0) then 0
  else if x ≥ 255 then 255
  else
    let down := x.floor
    let isUp := x - down > 0.5 || (x - down == 0.5 && down.toUInt64 % 2 == 1)
    down.toUInt64 + (if isUp then 1 else 0)

/-- The bits of a value in this type. -/
def bitsOf (t : ElementType) : Element → UInt64
  | .big n => (n % (2 ^ 64 : Nat)).toNat.toUInt64
  | .num x => match t with
    | .uint8Clamped => clamped x
    | .float32 => x.toFloat32.toBits.toUInt64
    | .float64 => x.toBits
    | _ => (toUint32 x).toUInt64

/-- The bytes with an element written at one of them. -/
def write (t : ElementType) (bytes : ByteArray) (at_ : Nat) (e : Element) : ByteArray :=
  let bits := t.bitsOf e
  (List.range t.size).foldl (fun (bytes : ByteArray) i => bytes.set! (at_ + i) (bits >>> (8 * i).toUInt64).toUInt8) bytes

end ElementType

-- 0xC0000000 as four bytes is -2 as a float, and -1 is 255 as a byte without a sign.
#guard (ElementType.float32.read ⟨#[0, 0, 0, 0xC0]⟩ 0) matches .num (-2)
#guard (ElementType.uint8.read (ElementType.int32.write ⟨.replicate 4 0⟩ 0 (.num (-1))) 3) matches .num 255
#guard (ElementType.int16.read (ElementType.int16.write ⟨.replicate 4 0⟩ 2 (.num 65534)) 2) matches .num (-2)
#guard (ElementType.uint8Clamped.read (ElementType.uint8Clamped.write ⟨#[0]⟩ 0 (.num 2.5)) 0) matches .num 2
#guard (ElementType.bigInt64.read (ElementType.bigInt64.write ⟨.replicate 8 0⟩ 0 (.big (-3))) 0) matches .big (-3)

end Minify.Search.Quick
