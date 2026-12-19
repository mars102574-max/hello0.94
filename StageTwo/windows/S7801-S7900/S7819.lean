import Direct300.Schedule

namespace Direct300.S7819

def slice : Slice := ⟨27003286498, 27006584804, 91031214739, 91042858686, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206145 := by decide +kernel

def plan : Schedule 27003286498 27006584804 91031214739 91042858686 :=
  .leaf slice bounds.1

end Direct300.S7819
