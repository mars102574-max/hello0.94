import Direct300.Schedule

namespace Direct300.S0698

def slice : Slice := ⟨2701494109, 2705170482, 8117225300, 8128857272, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 229774 := by decide +kernel

def plan : Schedule 2701494109 2705170482 8117225300 8128857272 :=
  .leaf slice bounds.1

end Direct300.S0698
