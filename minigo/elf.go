package minigo

const (
	loadAddr   uint64 = 0x10000
	headerSize uint64 = 64 + 56
)

func put16(b []byte, v uint16) []byte {
	return append(b, byte(v), byte(v>>8))
}

func put32(b []byte, v uint32) []byte {
	return append(b, byte(v), byte(v>>8), byte(v>>16), byte(v>>24))
}

func put64(b []byte, v uint64) []byte {
	return put32(put32(b, uint32(v)), uint32(v>>32))
}

// elf wraps code in a static executable: one read-execute segment that holds
// the whole file, entered at the first instruction.
func elf(code []uint32) []byte {
	size := headerSize + 4*uint64(len(code))

	// File header.
	b := []byte{0x7f, 'E', 'L', 'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
	b = put16(b, 2)                   // e_type: ET_EXEC
	b = put16(b, 243)                 // e_machine: EM_RISCV
	b = put32(b, 1)                   // e_version
	b = put64(b, loadAddr+headerSize) // e_entry
	b = put64(b, 64)                  // e_phoff
	b = put64(b, 0)                   // e_shoff
	b = put32(b, 0)                   // e_flags
	b = put16(b, 64)                  // e_ehsize
	b = put16(b, 56)                  // e_phentsize
	b = put16(b, 1)                   // e_phnum
	b = put16(b, 64)                  // e_shentsize
	b = put16(b, 0)                   // e_shnum
	b = put16(b, 0)                   // e_shstrndx

	// Program header.
	b = put32(b, 1)        // p_type: PT_LOAD
	b = put32(b, 5)        // p_flags: PF_R | PF_X
	b = put64(b, 0)        // p_offset
	b = put64(b, loadAddr) // p_vaddr
	b = put64(b, loadAddr) // p_paddr
	b = put64(b, size)     // p_filesz
	b = put64(b, size)     // p_memsz
	b = put64(b, 0x1000)   // p_align

	for _, w := range code {
		b = put32(b, w)
	}
	return b
}
