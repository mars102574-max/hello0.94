import Direct300.Schedule

namespace Direct300.S1432

def slice : Slice := ⟨5350351428, 5353909672, 16658194476, 16669839486, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222391 := by decide +kernel

def plan : Schedule 5350351428 5353909672 16658194476 16669839486 :=
  .leaf slice bounds.1

end Direct300.S1432
