import Direct300.Schedule

namespace Direct300.S1020

def slice : Slice := ⟨3874057257, 3877668188, 11862719520, 11874351489, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225684 := by decide +kernel

def plan : Schedule 3874057257 3877668188 11862719520 11874351489 :=
  .leaf slice bounds.1

end Direct300.S1020
