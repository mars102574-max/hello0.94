import Direct300.Schedule

namespace Direct300.S5219

def slice : Slice := ⟨18357275246, 18360631951, 60756946283, 60768590233, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209795 := by decide +kernel

def plan : Schedule 18357275246 18360631951 60756946283 60768590233 :=
  .leaf slice bounds.1

end Direct300.S5219
