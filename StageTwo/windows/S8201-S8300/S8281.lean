import Direct300.Schedule

namespace Direct300.S8281

def slice : Slice := ⟨28525210271, 28528500445, 96410719363, 96422363311, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205636 := by decide +kernel

def plan : Schedule 28525210271 28528500445 96410719363 96422363311 :=
  .leaf slice bounds.1

end Direct300.S8281
