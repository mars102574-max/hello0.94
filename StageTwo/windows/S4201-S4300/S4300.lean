import Direct300.Schedule

namespace Direct300.S4300

def slice : Slice := ⟨15259699999, 15263085715, 50056081518, 50067726526, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211608 := by decide +kernel

def plan : Schedule 15259699999 15263085715 50056081518 50067726526 :=
  .leaf slice bounds.1

end Direct300.S4300
