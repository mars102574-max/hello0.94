import Direct300.Schedule

namespace Direct300.S6485

def slice : Slice := ⟨22586076479, 22589401561, 75498186231, 75509830181, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207818 := by decide +kernel

def plan : Schedule 22586076479 22589401561 75498186231 75509830181 :=
  .leaf slice bounds.1

end Direct300.S6485
