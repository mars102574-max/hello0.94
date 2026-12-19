import Direct300.Schedule

namespace Direct300.S7308

def slice : Slice := ⟨25315417717, 25318725649, 85081156592, 85092800542, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206746 := by decide +kernel

def plan : Schedule 25315417717 25318725649 85081156592 85092800542 :=
  .leaf slice bounds.1

end Direct300.S7308
