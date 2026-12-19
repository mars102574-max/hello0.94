import Direct300.Schedule

namespace Direct300.S6298

def slice : Slice := ⟨21963891029, 21967220337, 73320767690, 73332411639, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208082 := by decide +kernel

def plan : Schedule 21963891029 21967220337 73320767690 73332411639 :=
  .leaf slice bounds.1

end Direct300.S6298
