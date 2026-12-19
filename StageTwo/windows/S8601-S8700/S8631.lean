import Direct300.Schedule

namespace Direct300.S8631

def slice : Slice := ⟨29675744606, 29679028940, 100486101656, 100497745604, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205271 := by decide +kernel

def plan : Schedule 29675744606 29679028940 100486101656 100497745604 :=
  .leaf slice bounds.1

end Direct300.S8631
