import Direct300.Schedule

namespace Direct300.S8844

def slice : Slice := ⟨30374942672, 30378223576, 102966262880, 102977906828, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205057 := by decide +kernel

def plan : Schedule 30374942672 30378223576 102966262880 102977906828 :=
  .leaf slice bounds.1

end Direct300.S8844
