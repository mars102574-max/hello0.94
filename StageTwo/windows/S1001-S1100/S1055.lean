import Direct300.Schedule

namespace Direct300.S1055

def slice : Slice := ⟨4000342160, 4003947381, 12269838456, 12281470427, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225327 := by decide +kernel

def plan : Schedule 4000342160 4003947381 12269838456 12281470427 :=
  .leaf slice bounds.1

end Direct300.S1055
