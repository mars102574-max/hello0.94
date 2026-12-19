import Direct300.Schedule

namespace Direct300.S9384

def slice : Slice := ⟨32144367899, 32147640495, 109253995556, 109265639507, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204538 := by decide +kernel

def plan : Schedule 32144367899 32147640495 109253995556 109265639507 :=
  .leaf slice bounds.1

end Direct300.S9384
