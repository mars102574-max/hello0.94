import Direct300.Schedule

namespace Direct300.S1776

def slice : Slice := ⟨6568127357, 6571650477, 20664077718, 20675722729, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220195 := by decide +kernel

def plan : Schedule 6568127357 6571650477 20664077718 20675722729 :=
  .leaf slice bounds.1

end Direct300.S1776
