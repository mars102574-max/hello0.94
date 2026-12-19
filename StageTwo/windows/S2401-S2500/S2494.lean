import Direct300.Schedule

namespace Direct300.S2494

def slice : Slice := ⟨9077164322, 9080633411, 29025194490, 29036839497, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216819 := by decide +kernel

def plan : Schedule 9077164322 9080633411 29025194490 29036839497 :=
  .leaf slice bounds.1

end Direct300.S2494
