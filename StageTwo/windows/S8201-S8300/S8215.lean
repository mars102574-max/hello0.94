import Direct300.Schedule

namespace Direct300.S8215

def slice : Slice := ⟨28308020914, 28311312219, 95642218704, 95653862651, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205707 := by decide +kernel

def plan : Schedule 28308020914 28311312219 95642218704 95653862651 :=
  .leaf slice bounds.1

end Direct300.S8215
