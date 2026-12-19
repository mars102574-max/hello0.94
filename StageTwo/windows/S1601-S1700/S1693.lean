import Direct300.Schedule

namespace Direct300.S1693

def slice : Slice := ⟨6275385722, 6278916591, 19697541937, 19709186945, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220680 := by decide +kernel

def plan : Schedule 6275385722 6278916591 19697541937 19709186945 :=
  .leaf slice bounds.1

end Direct300.S1693
