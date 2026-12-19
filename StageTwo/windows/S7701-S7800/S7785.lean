import Direct300.Schedule

namespace Direct300.S7785

def slice : Slice := ⟨26891133241, 26894432166, 90635320460, 90646964406, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206183 := by decide +kernel

def plan : Schedule 26891133241 26894432166 90635320460 90646964406 :=
  .leaf slice bounds.1

end Direct300.S7785
