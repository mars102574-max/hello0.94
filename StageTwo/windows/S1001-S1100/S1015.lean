import Direct300.Schedule

namespace Direct300.S1015

def slice : Slice := ⟨3856000101, 3859611866, 11804559671, 11816191641, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225736 := by decide +kernel

def plan : Schedule 3856000101 3859611866 11804559671 11816191641 :=
  .leaf slice bounds.1

end Direct300.S1015
