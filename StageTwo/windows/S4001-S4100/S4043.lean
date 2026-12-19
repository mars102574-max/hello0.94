import Direct300.Schedule

namespace Direct300.S4043

def slice : Slice := ⟨14388392800, 14391787752, 47063314093, 47074959105, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212185 := by decide +kernel

def plan : Schedule 14388392800 14391787752 47063314093 47074959105 :=
  .leaf slice bounds.1

end Direct300.S4043
