import Direct300.Schedule

namespace Direct300.S0039

def slice : Slice := ⟨173665452, 177951017, 445960288, 457655726, 11695438⟩

theorem bounds : slice.Valid ∧ slice.pages = 267848 := by decide +kernel

def plan : Schedule 173665452 177951017 445960288 457655726 :=
  .leaf slice bounds.1

end Direct300.S0039
