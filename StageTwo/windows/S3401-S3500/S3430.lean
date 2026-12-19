import Direct300.Schedule

namespace Direct300.S3430

def slice : Slice := ⟨12299875613, 12303295448, 39924923313, 39936568325, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213740 := by decide +kernel

def plan : Schedule 12299875613 12303295448 39924923313 39936568325 :=
  .leaf slice bounds.1

end Direct300.S3430
