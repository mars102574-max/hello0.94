import Direct300.Schedule

namespace Direct300.S6362

def slice : Slice := ⟨22176920615, 22180248462, 74065980453, 74077624404, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207991 := by decide +kernel

def plan : Schedule 22176920615 22180248462 74065980453 74077624404 :=
  .leaf slice bounds.1

end Direct300.S6362
