import Direct300.Schedule

namespace Direct300.S8242

def slice : Slice := ⟨28396880132, 28400170974, 95956605336, 95968249286, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205678 := by decide +kernel

def plan : Schedule 28396880132 28400170974 95956605336 95968249286 :=
  .leaf slice bounds.1

end Direct300.S8242
