import Direct300.Schedule

namespace Direct300.S5633

def slice : Slice := ⟨19744610240, 19747955763, 65577541339, 65589185286, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209096 := by decide +kernel

def plan : Schedule 19744610240 19747955763 65577541339 65589185286 :=
  .leaf slice bounds.1

end Direct300.S5633
