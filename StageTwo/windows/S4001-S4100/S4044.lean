import Direct300.Schedule

namespace Direct300.S4044

def slice : Slice := ⟨14391787752, 14395182666, 47074959105, 47086604113, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212183 := by decide +kernel

def plan : Schedule 14391787752 14395182666 47074959105 47086604113 :=
  .leaf slice bounds.1

end Direct300.S4044
