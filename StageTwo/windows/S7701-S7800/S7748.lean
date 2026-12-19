import Direct300.Schedule

namespace Direct300.S7748

def slice : Slice := ⟨26769060135, 26772359738, 90204494330, 90216138281, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206226 := by decide +kernel

def plan : Schedule 26769060135 26772359738 90204494330 90216138281 :=
  .leaf slice bounds.1

end Direct300.S7748
