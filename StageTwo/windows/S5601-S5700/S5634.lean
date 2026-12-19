import Direct300.Schedule

namespace Direct300.S5634

def slice : Slice := ⟨19747955763, 19751301261, 65589185286, 65600829237, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209094 := by decide +kernel

def plan : Schedule 19747955763 19751301261 65589185286 65600829237 :=
  .leaf slice bounds.1

end Direct300.S5634
