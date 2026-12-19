import Direct300.Schedule

namespace Direct300.S1766

def slice : Slice := ⟨6532891144, 6536415176, 20547627625, 20559272634, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220252 := by decide +kernel

def plan : Schedule 6532891144 6536415176 20547627625 20559272634 :=
  .leaf slice bounds.1

end Direct300.S1766
