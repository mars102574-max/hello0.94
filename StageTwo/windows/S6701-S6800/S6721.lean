import Direct300.Schedule

namespace Direct300.S6721

def slice : Slice := ⟨23370186799, 23373506731, 78246158291, 78257802238, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207496 := by decide +kernel

def plan : Schedule 23370186799 23373506731 78246158291 78257802238 :=
  .leaf slice bounds.1

end Direct300.S6721
