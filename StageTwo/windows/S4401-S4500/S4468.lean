import Direct300.Schedule

namespace Direct300.S4468

def slice : Slice := ⟨15827989682, 15831369372, 52012340279, 52023984227, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211231 := by decide +kernel

def plan : Schedule 15827989682 15831369372 52012340279 52023984227 :=
  .leaf slice bounds.1

end Direct300.S4468
