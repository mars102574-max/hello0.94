import Direct300.Schedule

namespace Direct300.S8133

def slice : Slice := ⟨28038075052, 28041367777, 94687414850, 94699058800, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205796 := by decide +kernel

def plan : Schedule 28038075052 28041367777 94687414850 94699058800 :=
  .leaf slice bounds.1

end Direct300.S8133
