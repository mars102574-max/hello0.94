import Direct300.Schedule

namespace Direct300.S1836

def slice : Slice := ⟨6779355461, 6782873221, 21362778286, 21374423296, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219860 := by decide +kernel

def plan : Schedule 6779355461 6782873221 21362778286 21374423296 :=
  .leaf slice bounds.1

end Direct300.S1836
