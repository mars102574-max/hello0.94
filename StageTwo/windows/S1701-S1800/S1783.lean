import Direct300.Schedule

namespace Direct300.S1783

def slice : Slice := ⟨6592787289, 6596309774, 20745592785, 20757237796, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220156 := by decide +kernel

def plan : Schedule 6592787289 6596309774 20745592785 20757237796 :=
  .leaf slice bounds.1

end Direct300.S1783
