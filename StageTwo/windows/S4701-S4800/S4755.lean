import Direct300.Schedule

namespace Direct300.S4755

def slice : Slice := ⟨16796623569, 16799994013, 55354153757, 55365797709, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210653 := by decide +kernel

def plan : Schedule 16796623569 16799994013 55354153757 55365797709 :=
  .leaf slice bounds.1

end Direct300.S4755
