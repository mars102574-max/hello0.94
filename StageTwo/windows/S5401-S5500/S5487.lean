import Direct300.Schedule

namespace Direct300.S5487

def slice : Slice := ⟨19255883017, 19259232379, 63877524725, 63889168674, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209336 := by decide +kernel

def plan : Schedule 19255883017 19259232379 63877524725 63889168674 :=
  .leaf slice bounds.1

end Direct300.S5487
