import Direct300.Schedule

namespace Direct300.S0768

def slice : Slice := ⟨2958253765, 2961913435, 8931463175, 8943095145, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228730 := by decide +kernel

def plan : Schedule 2958253765 2961913435 8931463175 8943095145 :=
  .leaf slice bounds.1

end Direct300.S0768
