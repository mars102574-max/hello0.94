import Direct300.Schedule

namespace Direct300.S5156

def slice : Slice := ⟨18145745790, 18149104281, 60023377469, 60035021419, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209906 := by decide +kernel

def plan : Schedule 18145745790 18149104281 60023377469 60035021419 :=
  .leaf slice bounds.1

end Direct300.S5156
