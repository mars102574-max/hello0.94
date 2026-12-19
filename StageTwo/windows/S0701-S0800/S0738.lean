import Direct300.Schedule

namespace Direct300.S0738

def slice : Slice := ⟨2848356769, 2852023385, 8582504085, 8594136056, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229164 := by decide +kernel

def plan : Schedule 2848356769 2852023385 8582504085 8594136056 :=
  .leaf slice bounds.1

end Direct300.S0738
