import Direct300.Schedule

namespace Direct300.S4661

def slice : Slice := ⟨16479661778, 16483035182, 54259622513, 54271266463, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210838 := by decide +kernel

def plan : Schedule 16479661778 16483035182 54259622513 54271266463 :=
  .leaf slice bounds.1

end Direct300.S4661
