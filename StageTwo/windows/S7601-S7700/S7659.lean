import Direct300.Schedule

namespace Direct300.S7659

def slice : Slice := ⟨26475321725, 26478622970, 89168182834, 89179826781, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206328 := by decide +kernel

def plan : Schedule 26475321725 26478622970 89168182834 89179826781 :=
  .leaf slice bounds.1

end Direct300.S7659
