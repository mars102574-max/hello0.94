import Direct300.Schedule

namespace Direct300.S4723

def slice : Slice := ⟨16688752891, 16692124335, 54981547377, 54993191325, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210716 := by decide +kernel

def plan : Schedule 16688752891 16692124335 54981547377 54993191325 :=
  .leaf slice bounds.1

end Direct300.S4723
