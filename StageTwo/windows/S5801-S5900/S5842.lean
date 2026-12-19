import Direct300.Schedule

namespace Direct300.S5842

def slice : Slice := ⟨20443268661, 20446608874, 68011126762, 68022770713, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208764 := by decide +kernel

def plan : Schedule 20443268661 20446608874 68011126762 68022770713 :=
  .leaf slice bounds.1

end Direct300.S5842
