import Direct300.Schedule

namespace Direct300.S7750

def slice : Slice := ⟨26775659322, 26778958888, 90227782229, 90239426178, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206223 := by decide +kernel

def plan : Schedule 26775659322 26778958888 90227782229 90239426178 :=
  .leaf slice bounds.1

end Direct300.S7750
