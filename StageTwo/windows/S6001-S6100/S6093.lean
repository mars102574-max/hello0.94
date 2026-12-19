import Direct300.Schedule

namespace Direct300.S6093

def slice : Slice := ⟨21280892191, 21284226292, 70933758063, 70945402015, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208382 := by decide +kernel

def plan : Schedule 21280892191 21284226292 70933758063 70945402015 :=
  .leaf slice bounds.1

end Direct300.S6093
