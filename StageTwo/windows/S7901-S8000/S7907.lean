import Direct300.Schedule

namespace Direct300.S7907

def slice : Slice := ⟨27293468260, 27296764978, 92055882287, 92067526234, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206045 := by decide +kernel

def plan : Schedule 27293468260 27296764978 92055882287 92067526234 :=
  .leaf slice bounds.1

end Direct300.S7907
