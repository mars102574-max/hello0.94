import Direct300.Schedule

namespace Direct300.S5163

def slice : Slice := ⟨18169254629, 18172612920, 60104885118, 60116529065, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209894 := by decide +kernel

def plan : Schedule 18169254629 18172612920 60104885118 60116529065 :=
  .leaf slice bounds.1

end Direct300.S5163
