import Direct300.Schedule

namespace Direct300.S1767

def slice : Slice := ⟨6536415176, 6539939117, 20559272634, 20570917643, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220247 := by decide +kernel

def plan : Schedule 6536415176 6539939117 20559272634 20570917643 :=
  .leaf slice bounds.1

end Direct300.S1767
