import Direct300.Schedule

namespace Direct300.S7667

def slice : Slice := ⟨26501731168, 26505032265, 89261334428, 89272978378, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206319 := by decide +kernel

def plan : Schedule 26501731168 26505032265 89261334428 89272978378 :=
  .leaf slice bounds.1

end Direct300.S7667
