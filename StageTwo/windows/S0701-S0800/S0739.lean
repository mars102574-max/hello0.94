import Direct300.Schedule

namespace Direct300.S0739

def slice : Slice := ⟨2852023385, 2855689764, 8594136056, 8605768025, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 229149 := by decide +kernel

def plan : Schedule 2852023385 2855689764 8594136056 8605768025 :=
  .leaf slice bounds.1

end Direct300.S0739
