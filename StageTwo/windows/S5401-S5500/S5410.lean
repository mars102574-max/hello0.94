import Direct300.Schedule

namespace Direct300.S5410

def slice : Slice := ⟨18997901649, 19001253081, 62980940619, 62992584570, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209465 := by decide +kernel

def plan : Schedule 18997901649 19001253081 62980940619 62992584570 :=
  .leaf slice bounds.1

end Direct300.S5410
