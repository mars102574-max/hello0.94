import Direct300.Schedule

namespace Direct300.S6757

def slice : Slice := ⟨23489690915, 23493010080, 78665340467, 78676984418, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207448 := by decide +kernel

def plan : Schedule 23489690915 23493010080 78665340467 78676984418 :=
  .leaf slice bounds.1

end Direct300.S6757
