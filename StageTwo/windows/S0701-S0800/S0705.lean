import Direct300.Schedule

namespace Direct300.S0705

def slice : Slice := ⟨2727223453, 2730898075, 8198649089, 8210281060, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229664 := by decide +kernel

def plan : Schedule 2727223453 2730898075 8198649089 8210281060 :=
  .leaf slice bounds.1

end Direct300.S0705
