import Direct300.Schedule

namespace Direct300.S8057

def slice : Slice := ⟨27787776861, 27791070916, 93802474694, 93814118646, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205879 := by decide +kernel

def plan : Schedule 27787776861 27791070916 93802474694 93814118646 :=
  .leaf slice bounds.1

end Direct300.S8057
