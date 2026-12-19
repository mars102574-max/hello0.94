import Direct300.Schedule

namespace Direct300.S4921

def slice : Slice := ⟨17355695793, 17359061160, 57287049360, 57298693308, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210336 := by decide +kernel

def plan : Schedule 17355695793 17359061160 57287049360 57298693308 :=
  .leaf slice bounds.1

end Direct300.S4921
