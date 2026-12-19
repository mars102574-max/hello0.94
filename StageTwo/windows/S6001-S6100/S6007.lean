import Direct300.Schedule

namespace Direct300.S6007

def slice : Slice := ⟨20994070032, 20997406196, 69932378414, 69944022365, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208511 := by decide +kernel

def plan : Schedule 20994070032 20997406196 69932378414 69944022365 :=
  .leaf slice bounds.1

end Direct300.S6007
