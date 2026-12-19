import Direct300.Schedule

namespace Direct300.S8031

def slice : Slice := ⟨27702125272, 27705419784, 93499732014, 93511375963, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205907 := by decide +kernel

def plan : Schedule 27702125272 27705419784 93499732014 93511375963 :=
  .leaf slice bounds.1

end Direct300.S8031
