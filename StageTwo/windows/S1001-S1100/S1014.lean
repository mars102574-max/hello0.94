import Direct300.Schedule

namespace Direct300.S1014

def slice : Slice := ⟨3852388169, 3856000101, 11792927701, 11804559671, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225746 := by decide +kernel

def plan : Schedule 3852388169 3856000101 11792927701 11804559671 :=
  .leaf slice bounds.1

end Direct300.S1014
