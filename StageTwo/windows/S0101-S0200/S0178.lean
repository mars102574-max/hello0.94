import Direct300.Schedule

namespace Direct300.S0178

def slice : Slice := ⟨737114999, 741053523, 2062450691, 2074099204, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 246158 := by decide +kernel

def plan : Schedule 737114999 741053523 2062450691 2074099204 :=
  .leaf slice bounds.1

end Direct300.S0178
