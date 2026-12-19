import Direct300.Schedule

namespace Direct300.S4724

def slice : Slice := ⟨16692124335, 16695495748, 54993191325, 55004835276, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210714 := by decide +kernel

def plan : Schedule 16692124335 16695495748 54993191325 55004835276 :=
  .leaf slice bounds.1

end Direct300.S4724
