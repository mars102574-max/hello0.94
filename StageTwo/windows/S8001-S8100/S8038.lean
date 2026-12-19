import Direct300.Schedule

namespace Direct300.S8038

def slice : Slice := ⟨27725186487, 27728480875, 93581239660, 93592883606, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205900 := by decide +kernel

def plan : Schedule 27725186487 27728480875 93581239660 93592883606 :=
  .leaf slice bounds.1

end Direct300.S8038
