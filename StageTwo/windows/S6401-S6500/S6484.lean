import Direct300.Schedule

namespace Direct300.S6484

def slice : Slice := ⟨22582751375, 22586076479, 75486542281, 75498186231, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207819 := by decide +kernel

def plan : Schedule 22582751375 22586076479 75486542281 75498186231 :=
  .leaf slice bounds.1

end Direct300.S6484
