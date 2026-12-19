import Direct300.Schedule

namespace Direct300.S6610

def slice : Slice := ⟨23001540455, 23004862784, 76953679907, 76965323854, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207646 := by decide +kernel

def plan : Schedule 23001540455 23004862784 76953679907 76965323854 :=
  .leaf slice bounds.1

end Direct300.S6610
