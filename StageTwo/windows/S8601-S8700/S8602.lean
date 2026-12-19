import Direct300.Schedule

namespace Direct300.S8602

def slice : Slice := ⟨29580491801, 29583776609, 100148427124, 100160071071, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205301 := by decide +kernel

def plan : Schedule 29580491801 29583776609 100148427124 100160071071 :=
  .leaf slice bounds.1

end Direct300.S8602
