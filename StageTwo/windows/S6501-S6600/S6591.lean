import Direct300.Schedule

namespace Direct300.S6591

def slice : Slice := ⟨22938412050, 22941734794, 76732444869, 76744088818, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207672 := by decide +kernel

def plan : Schedule 22938412050 22941734794 76732444869 76744088818 :=
  .leaf slice bounds.1

end Direct300.S6591
