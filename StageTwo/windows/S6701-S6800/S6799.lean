import Direct300.Schedule

namespace Direct300.S6799

def slice : Slice := ⟨23629077542, 23632395816, 79154386342, 79166030293, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207393 := by decide +kernel

def plan : Schedule 23629077542 23632395816 79154386342 79166030293 :=
  .leaf slice bounds.1

end Direct300.S6799
