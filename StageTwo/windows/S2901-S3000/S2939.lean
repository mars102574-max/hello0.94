import Direct300.Schedule

namespace Direct300.S2939

def slice : Slice := ⟨10615068131, 10618511672, 34207223686, 34218868696, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215222 := by decide +kernel

def plan : Schedule 10615068131 10618511672 34207223686 34218868696 :=
  .leaf slice bounds.1

end Direct300.S2939
