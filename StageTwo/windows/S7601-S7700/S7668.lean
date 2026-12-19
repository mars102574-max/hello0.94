import Direct300.Schedule

namespace Direct300.S7668

def slice : Slice := ⟨26505032265, 26508333343, 89272978378, 89284622326, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206318 := by decide +kernel

def plan : Schedule 26505032265 26508333343 89272978378 89284622326 :=
  .leaf slice bounds.1

end Direct300.S7668
