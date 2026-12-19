import Direct300.Schedule

namespace Direct300.S3896

def slice : Slice := ⟨13888925218, 13892325744, 45351497707, 45363142718, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212533 := by decide +kernel

def plan : Schedule 13888925218 13892325744 45351497707 45363142718 :=
  .leaf slice bounds.1

end Direct300.S3896
