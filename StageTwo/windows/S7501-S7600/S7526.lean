import Direct300.Schedule

namespace Direct300.S7526

def slice : Slice := ⟨26036089530, 26039393269, 87619537564, 87631181513, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206484 := by decide +kernel

def plan : Schedule 26036089530 26039393269 87619537564 87631181513 :=
  .leaf slice bounds.1

end Direct300.S7526
