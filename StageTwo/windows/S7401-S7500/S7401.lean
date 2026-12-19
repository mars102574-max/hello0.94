import Direct300.Schedule

namespace Direct300.S7401

def slice : Slice := ⟨25622972160, 25626278287, 86164043886, 86175687836, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206633 := by decide +kernel

def plan : Schedule 25622972160 25626278287 86164043886 86175687836 :=
  .leaf slice bounds.1

end Direct300.S7401
