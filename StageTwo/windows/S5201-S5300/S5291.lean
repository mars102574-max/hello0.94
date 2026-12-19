import Direct300.Schedule

namespace Direct300.S5291

def slice : Slice := ⟨18598886411, 18602241104, 61595310641, 61606954591, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209669 := by decide +kernel

def plan : Schedule 18598886411 18602241104 61595310641 61606954591 :=
  .leaf slice bounds.1

end Direct300.S5291
