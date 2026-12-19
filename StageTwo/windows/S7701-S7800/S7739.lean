import Direct300.Schedule

namespace Direct300.S7739

def slice : Slice := ⟨26739362885, 26742662653, 90099698787, 90111342736, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206236 := by decide +kernel

def plan : Schedule 26739362885 26742662653 90099698787 90111342736 :=
  .leaf slice bounds.1

end Direct300.S7739
