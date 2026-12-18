import MiniGo.Asm

/-!
The executable file around the code: a static ELF file with one read-execute
segment, which holds the whole file. Execution starts at the first instruction.
-/

namespace MiniGo

/-- The address the file is loaded at. -/
def loadAddr : BitVec 64 := 0x10000

/-- The size of the headers that precede the code. -/
def headerSize : Nat := 64 + 56

def u16 (x : BitVec 16) : List Byte := littleEndian 2 x
def u32 (x : BitVec 32) : List Byte := littleEndian 4 x
def u64 (x : BitVec 64) : List Byte := littleEndian 8 x

def elfHeader : List Byte :=
  [0x7f, 0x45, 0x4c, 0x46] ++      -- magic number
  [2, 1, 1, 0] ++                  -- 64-bit, little-endian, version 1, System V ABI
  u64 0 ++                         -- padding
  u16 2 ++                         -- e_type: ET_EXEC
  u16 243 ++                       -- e_machine: EM_RISCV
  u32 1 ++                         -- e_version
  u64 (loadAddr + headerSize) ++   -- e_entry
  u64 64 ++                        -- e_phoff
  u64 0 ++                         -- e_shoff
  u32 0 ++                         -- e_flags
  u16 64 ++                        -- e_ehsize
  u16 56 ++                        -- e_phentsize
  u16 1 ++                         -- e_phnum
  u16 64 ++                        -- e_shentsize
  u16 0 ++                         -- e_shnum
  u16 0                            -- e_shstrndx

/-- The program header, for a file of `size` bytes. -/
def programHeader (size : Nat) : List Byte :=
  u32 1 ++                         -- p_type: PT_LOAD
  u32 5 ++                         -- p_flags: PF_R | PF_X
  u64 0 ++                         -- p_offset
  u64 loadAddr ++                  -- p_vaddr
  u64 loadAddr ++                  -- p_paddr
  u64 (BitVec.ofNat 64 size) ++    -- p_filesz
  u64 (BitVec.ofNat 64 size) ++    -- p_memsz
  u64 0x1000                       -- p_align

def elf (code : List Byte) : List Byte :=
  elfHeader ++ programHeader (headerSize + code.length) ++ code

end MiniGo
