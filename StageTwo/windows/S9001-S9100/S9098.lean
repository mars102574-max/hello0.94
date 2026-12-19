import Direct300.Schedule

namespace Direct300.S9098

def slice : Slice := ⟨31207787051, 31211063981, 105923826027, 105935469977, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204809 := by decide +kernel

def plan : Schedule 31207787051 31211063981 105923826027 105935469977 :=
  .leaf slice bounds.1

end Direct300.S9098
