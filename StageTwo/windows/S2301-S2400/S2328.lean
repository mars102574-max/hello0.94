import Direct300.Schedule

namespace Direct300.S2328

def slice : Slice := ⟨8500402452, 8503882371, 27092122923, 27103767933, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217495 := by decide +kernel

def plan : Schedule 8500402452 8503882371 27092122923 27103767933 :=
  .leaf slice bounds.1

end Direct300.S2328
