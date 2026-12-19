import Direct300.Schedule

namespace Direct300.S8410

def slice : Slice := ⟨28949502668, 28952790659, 97912788837, 97924432786, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205500 := by decide +kernel

def plan : Schedule 28949502668 28952790659 97912788837 97924432786 :=
  .leaf slice bounds.1

end Direct300.S8410
