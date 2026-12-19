import Direct300.Schedule

namespace Direct300.S6590

def slice : Slice := ⟨22935089284, 22938412050, 76720800919, 76732444869, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207673 := by decide +kernel

def plan : Schedule 22935089284 22938412050 76720800919 76732444869 :=
  .leaf slice bounds.1

end Direct300.S6590
