import Direct300.Schedule

namespace Direct300.S7611

def slice : Slice := ⟨26316840054, 26320142194, 88609273264, 88620917213, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206384 := by decide +kernel

def plan : Schedule 26316840054 26320142194 88609273264 88620917213 :=
  .leaf slice bounds.1

end Direct300.S7611
