import Direct300.Schedule

namespace Direct300.S4364

def slice : Slice := ⟨15476316150, 15479699660, 50801362121, 50813007131, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211470 := by decide +kernel

def plan : Schedule 15476316150 15479699660 50801362121 50813007131 :=
  .leaf slice bounds.1

end Direct300.S4364
