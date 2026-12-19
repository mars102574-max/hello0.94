import Direct300.Schedule

namespace Direct300.S1039

def slice : Slice := ⟨3942636719, 3946244524, 12083726942, 12095358911, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225488 := by decide +kernel

def plan : Schedule 3942636719 3946244524 12083726942 12095358911 :=
  .leaf slice bounds.1

end Direct300.S1039
