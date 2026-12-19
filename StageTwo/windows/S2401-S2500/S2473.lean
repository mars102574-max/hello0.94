import Direct300.Schedule

namespace Direct300.S2473

def slice : Slice := ⟨9004298879, 9007769294, 28780649293, 28792294300, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216901 := by decide +kernel

def plan : Schedule 9004298879 9007769294 28780649293 28792294300 :=
  .leaf slice bounds.1

end Direct300.S2473
