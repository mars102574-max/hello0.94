import Direct300.Schedule

namespace Direct300.S4846

def slice : Slice := ⟨17103207210, 17106574848, 56413753154, 56425397105, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210478 := by decide +kernel

def plan : Schedule 17103207210 17106574848 56413753154 56425397105 :=
  .leaf slice bounds.1

end Direct300.S4846
