import Direct300.Schedule

namespace Direct300.S4356

def slice : Slice := ⟨15449246840, 15452630623, 50708202047, 50719847054, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211487 := by decide +kernel

def plan : Schedule 15449246840 15452630623 50708202047 50719847054 :=
  .leaf slice bounds.1

end Direct300.S4356
