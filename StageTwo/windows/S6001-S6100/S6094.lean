import Direct300.Schedule

namespace Direct300.S6094

def slice : Slice := ⟨21284226292, 21287560368, 70945402015, 70957045961, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208380 := by decide +kernel

def plan : Schedule 21284226292 21287560368 70945402015 70957045961 :=
  .leaf slice bounds.1

end Direct300.S6094
