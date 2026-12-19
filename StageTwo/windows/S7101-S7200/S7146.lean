import Direct300.Schedule

namespace Direct300.S7146

def slice : Slice := ⟨24779272637, 24782583773, 83194836789, 83206480737, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206946 := by decide +kernel

def plan : Schedule 24779272637 24782583773 83194836789 83206480737 :=
  .leaf slice bounds.1

end Direct300.S7146
