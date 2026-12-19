import Direct300.Schedule

namespace Direct300.S5959

def slice : Slice := ⟨20833905674, 20837243003, 69373468842, 69385112793, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208584 := by decide +kernel

def plan : Schedule 20833905674 20837243003 69373468842 69385112793 :=
  .leaf slice bounds.1

end Direct300.S5959
