import Direct300.Schedule

namespace Direct300.S5359

def slice : Slice := ⟨18826942623, 18830295442, 62387099200, 62398743148, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209552 := by decide +kernel

def plan : Schedule 18826942623 18830295442 62387099200 62398743148 :=
  .leaf slice bounds.1

end Direct300.S5359
