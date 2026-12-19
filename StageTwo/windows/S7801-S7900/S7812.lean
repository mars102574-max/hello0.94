import Direct300.Schedule

namespace Direct300.S7812

def slice : Slice := ⟨26980197841, 26983496275, 90949707093, 90961351041, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206153 := by decide +kernel

def plan : Schedule 26980197841 26983496275 90949707093 90961351041 :=
  .leaf slice bounds.1

end Direct300.S7812
