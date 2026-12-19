import Direct300.Schedule

namespace Direct300.S8753

def slice : Slice := ⟨30076313579, 30079595938, 101906663484, 101918307433, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205148 := by decide +kernel

def plan : Schedule 30076313579 30079595938 101906663484 101918307433 :=
  .leaf slice bounds.1

end Direct300.S8753
