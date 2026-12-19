import Direct300.Schedule

namespace Direct300.S6748

def slice : Slice := ⟨23459817478, 23463136834, 78560544924, 78572188874, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207460 := by decide +kernel

def plan : Schedule 23459817478 23463136834 78560544924 78572188874 :=
  .leaf slice bounds.1

end Direct300.S6748
