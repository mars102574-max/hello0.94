import Direct300.Schedule

namespace Direct300.S1837

def slice : Slice := ⟨6782873221, 6786390893, 21374423296, 21386068305, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219855 := by decide +kernel

def plan : Schedule 6782873221 6786390893 21374423296 21386068305 :=
  .leaf slice bounds.1

end Direct300.S1837
