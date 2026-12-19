import Direct300.Schedule

namespace Direct300.S4754

def slice : Slice := ⟨16793253095, 16796623569, 55342509809, 55354153757, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210655 := by decide +kernel

def plan : Schedule 16793253095 16796623569 55342509809 55354153757 :=
  .leaf slice bounds.1

end Direct300.S4754
