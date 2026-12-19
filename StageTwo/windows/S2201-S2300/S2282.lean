import Direct300.Schedule

namespace Direct300.S2282

def slice : Slice := ⟨8340252423, 8343735492, 26556452489, 26568097499, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217692 := by decide +kernel

def plan : Schedule 8340252423 8343735492 26556452489 26568097499 :=
  .leaf slice bounds.1

end Direct300.S2282
