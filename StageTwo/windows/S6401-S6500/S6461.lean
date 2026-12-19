import Direct300.Schedule

namespace Direct300.S6461

def slice : Slice := ⟨22506267838, 22509593455, 75218731445, 75230375396, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207852 := by decide +kernel

def plan : Schedule 22506267838 22509593455 75218731445 75230375396 :=
  .leaf slice bounds.1

end Direct300.S6461
