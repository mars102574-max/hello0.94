import Direct300.Schedule

namespace Direct300.S7603

def slice : Slice := ⟨26290422260, 26293724550, 88516121665, 88527765615, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206394 := by decide +kernel

def plan : Schedule 26290422260 26293724550 88516121665 88527765615 :=
  .leaf slice bounds.1

end Direct300.S7603
