import Direct300.Schedule

namespace Direct300.S7145

def slice : Slice := ⟨24775961480, 24779272637, 83183192837, 83194836789, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206948 := by decide +kernel

def plan : Schedule 24775961480 24779272637 83183192837 83194836789 :=
  .leaf slice bounds.1

end Direct300.S7145
