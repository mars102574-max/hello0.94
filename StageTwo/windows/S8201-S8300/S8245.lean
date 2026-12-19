import Direct300.Schedule

namespace Direct300.S8245

def slice : Slice := ⟨28406752606, 28410043396, 95991537185, 96003181133, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205675 := by decide +kernel

def plan : Schedule 28406752606 28410043396 95991537185 96003181133 :=
  .leaf slice bounds.1

end Direct300.S8245
