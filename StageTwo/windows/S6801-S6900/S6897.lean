import Direct300.Schedule

namespace Direct300.S6897

def slice : Slice := ⟨23954168442, 23957484661, 80295493384, 80307137335, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207264 := by decide +kernel

def plan : Schedule 23954168442 23957484661 80295493384 80307137335 :=
  .leaf slice bounds.1

end Direct300.S6897
