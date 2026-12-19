import Direct300.Schedule

namespace Direct300.S5910

def slice : Slice := ⟨20670346600, 20673685129, 68802915323, 68814559272, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208659 := by decide +kernel

def plan : Schedule 20670346600 20673685129 68802915323 68814559272 :=
  .leaf slice bounds.1

end Direct300.S5910
