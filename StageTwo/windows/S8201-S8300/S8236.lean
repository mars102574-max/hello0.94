import Direct300.Schedule

namespace Direct300.S8236

def slice : Slice := ⟨28377134722, 28380425666, 95886741641, 95898385588, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205684 := by decide +kernel

def plan : Schedule 28377134722 28380425666 95886741641 95898385588 :=
  .leaf slice bounds.1

end Direct300.S8236
