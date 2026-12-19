import Direct300.Schedule

namespace Direct300.S1721

def slice : Slice := ⟨6374214048, 6377742257, 20023602202, 20035247209, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220514 := by decide +kernel

def plan : Schedule 6374214048 6377742257 20023602202 20035247209 :=
  .leaf slice bounds.1

end Direct300.S1721
