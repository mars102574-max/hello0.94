import Direct300.Schedule

namespace Direct300.S7906

def slice : Slice := ⟨27290171524, 27293468260, 92044238338, 92055882287, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206046 := by decide +kernel

def plan : Schedule 27290171524 27293468260 92044238338 92055882287 :=
  .leaf slice bounds.1

end Direct300.S7906
