import Direct300.Schedule

namespace Direct300.S7459

def slice : Slice := ⟨25814695744, 25818000758, 86839392951, 86851036902, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206564 := by decide +kernel

def plan : Schedule 25814695744 25818000758 86839392951 86851036902 :=
  .leaf slice bounds.1

end Direct300.S7459
