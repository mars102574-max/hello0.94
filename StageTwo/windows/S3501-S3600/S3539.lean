import Direct300.Schedule

namespace Direct300.S3539

def slice : Slice := ⟨12672378939, 12675794011, 41194229343, 41205874351, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213442 := by decide +kernel

def plan : Schedule 12672378939 12675794011 41194229343 41205874351 :=
  .leaf slice bounds.1

end Direct300.S3539
