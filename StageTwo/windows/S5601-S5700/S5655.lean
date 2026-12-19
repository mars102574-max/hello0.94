import Direct300.Schedule

namespace Direct300.S5655

def slice : Slice := ⟨19818205777, 19821550731, 65833708225, 65845352173, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209060 := by decide +kernel

def plan : Schedule 19818205777 19821550731 65833708225 65845352173 :=
  .leaf slice bounds.1

end Direct300.S5655
