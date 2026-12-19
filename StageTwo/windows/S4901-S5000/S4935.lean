import Direct300.Schedule

namespace Direct300.S4935

def slice : Slice := ⟨17402808209, 17406173157, 57450064651, 57461708600, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210310 := by decide +kernel

def plan : Schedule 17402808209 17406173157 57450064651 57461708600 :=
  .leaf slice bounds.1

end Direct300.S4935
