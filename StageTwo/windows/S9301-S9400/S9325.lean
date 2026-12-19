import Direct300.Schedule

namespace Direct300.S9325

def slice : Slice := ⟨31951258315, 31954531793, 108567002542, 108578646491, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204593 := by decide +kernel

def plan : Schedule 31951258315 31954531793 108567002542 108578646491 :=
  .leaf slice bounds.1

end Direct300.S9325
