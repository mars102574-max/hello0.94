import Direct300.Schedule

namespace Direct300.S4874

def slice : Slice := ⟨17197489545, 17200856331, 56739783737, 56751427688, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210425 := by decide +kernel

def plan : Schedule 17197489545 17200856331 56739783737 56751427688 :=
  .leaf slice bounds.1

end Direct300.S4874
