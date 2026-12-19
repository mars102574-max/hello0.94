import Direct300.Schedule

namespace Direct300.S4912

def slice : Slice := ⟨17325406134, 17328771772, 57182253816, 57193897766, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210353 := by decide +kernel

def plan : Schedule 17325406134 17328771772 57182253816 57193897766 :=
  .leaf slice bounds.1

end Direct300.S4912
