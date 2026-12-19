import Direct300.Schedule

namespace Direct300.S5845

def slice : Slice := ⟨20453289224, 20456629362, 68046058610, 68057702559, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208759 := by decide +kernel

def plan : Schedule 20453289224 20456629362 68046058610 68057702559 :=
  .leaf slice bounds.1

end Direct300.S5845
