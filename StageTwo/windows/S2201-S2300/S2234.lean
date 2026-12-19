import Direct300.Schedule

namespace Direct300.S2234

def slice : Slice := ⟨8172983066, 8176469497, 25997492037, 26009137047, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217902 := by decide +kernel

def plan : Schedule 8172983066 8176469497 25997492037 26009137047 :=
  .leaf slice bounds.1

end Direct300.S2234
