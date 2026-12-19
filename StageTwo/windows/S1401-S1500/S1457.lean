import Direct300.Schedule

namespace Direct300.S1457

def slice : Slice := ⟨5439273223, 5442828617, 16949319714, 16960964721, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222213 := by decide +kernel

def plan : Schedule 5439273223 5442828617 16949319714 16960964721 :=
  .leaf slice bounds.1

end Direct300.S1457
