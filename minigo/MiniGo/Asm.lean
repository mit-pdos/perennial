/-!
The RV64IM instructions that the compiler uses, and their encoding.
-/

namespace MiniGo

abbrev Byte := BitVec 8
abbrev Reg := BitVec 5

/-- `x`, least significant byte first. -/
def littleEndian (n : Nat) (x : BitVec (8 * n)) : List Byte :=
  (List.range n).map fun i => x.extractLsb' (8 * i) 8

namespace Reg
def zero : Reg := 0
def sp : Reg := 2
def t0 : Reg := 5
def t1 : Reg := 6
def a0 : Reg := 10
def a7 : Reg := 17
end Reg

inductive Instr
  | addi (rd rs : Reg) (imm : BitVec 12)
  | slli (rd rs : Reg) (shift : BitVec 6)
  /-- Load the 8 bytes at `base + off` into `rd`. -/
  | ld (rd base : Reg) (off : BitVec 12)
  /-- Store `src` in the 8 bytes at `base + off`. -/
  | sd (src base : Reg) (off : BitVec 12)
  /-- If `a ≠ b`, jump `2 * off` bytes from this instruction. -/
  | bne (a b : Reg) (off : BitVec 12)
  | add (rd a b : Reg)
  | sub (rd a b : Reg)
  | mul (rd a b : Reg)
  | divu (rd a b : Reg)
  | remu (rd a b : Reg)
  | ecall
  deriving Repr, DecidableEq

/-- The fields of a register-register instruction. -/
def encodeR (funct7 : BitVec 7) (b a : Reg) (funct3 : BitVec 3) (rd : Reg) : BitVec 32 :=
  funct7 ++ b ++ a ++ funct3 ++ rd ++ 0b0110011#7

/-- The instruction word. Fields are listed from the most significant bit down,
as in the ISA manual. -/
def Instr.encode : Instr → BitVec 32
  | addi rd rs imm => imm ++ rs ++ 0b000#3 ++ rd ++ 0b0010011#7
  | slli rd rs shift => 0b000000#6 ++ shift ++ rs ++ 0b001#3 ++ rd ++ 0b0010011#7
  | ld rd base off => off ++ base ++ 0b011#3 ++ rd ++ 0b0000011#7
  | sd src base off =>
    off.extractLsb' 5 7 ++ src ++ base ++ 0b011#3 ++ off.extractLsb' 0 5 ++ 0b0100011#7
  | bne a b off =>
    off.extractLsb' 11 1 ++ off.extractLsb' 4 6 ++ b ++ a ++ 0b001#3 ++
      off.extractLsb' 0 4 ++ off.extractLsb' 10 1 ++ 0b1100011#7
  | add rd a b => encodeR 0b0000000 b a 0b000 rd
  | sub rd a b => encodeR 0b0100000 b a 0b000 rd
  | mul rd a b => encodeR 0b0000001 b a 0b000 rd
  | divu rd a b => encodeR 0b0000001 b a 0b101 rd
  | remu rd a b => encodeR 0b0000001 b a 0b111 rd
  | ecall => 0x00000073

/-- The bytes of `code` in memory. -/
def assemble (code : List Instr) : List Byte :=
  code.flatMap fun i => littleEndian 4 i.encode

end MiniGo
