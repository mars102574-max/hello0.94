import Direct300.Schedule

namespace Direct300.S8127

def slice : Slice := ⟨28018318337, 28021611166, 94617551155, 94629195102, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205802 := by decide +kernel

def plan : Schedule 28018318337 28021611166 94617551155 94629195102 :=
  .leaf slice bounds.1

end Direct300.S8127
