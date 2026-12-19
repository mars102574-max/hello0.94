import Direct300.Schedule

namespace Direct300.S0065

def slice : Slice := ⟨282784175, 286866500, 748112319, 759566599, 11454280⟩

theorem bounds : slice.Valid ∧ slice.pages = 255146 := by decide +kernel

def plan : Schedule 282784175 286866500 748112319 759566599 :=
  .leaf slice bounds.1

end Direct300.S0065
