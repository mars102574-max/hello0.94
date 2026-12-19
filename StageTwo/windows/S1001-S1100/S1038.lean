import Direct300.Schedule

namespace Direct300.S1038

def slice : Slice := ⟨3939028751, 3942636719, 12072094972, 12083726942, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225498 := by decide +kernel

def plan : Schedule 3939028751 3942636719 12072094972 12083726942 :=
  .leaf slice bounds.1

end Direct300.S1038
