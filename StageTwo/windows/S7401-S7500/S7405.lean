import Direct300.Schedule

namespace Direct300.S7405

def slice : Slice := ⟨25636196552, 25639502602, 86210619686, 86222263634, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206629 := by decide +kernel

def plan : Schedule 25636196552 25639502602 86210619686 86222263634 :=
  .leaf slice bounds.1

end Direct300.S7405
