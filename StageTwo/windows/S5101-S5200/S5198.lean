import Direct300.Schedule

namespace Direct300.S5198

def slice : Slice := ⟨18286777919, 18290135217, 60512423344, 60524067293, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209832 := by decide +kernel

def plan : Schedule 18286777919 18290135217 60512423344 60524067293 :=
  .leaf slice bounds.1

end Direct300.S5198
