import Direct300.Schedule

namespace Direct300.S4101

def slice : Slice := ⟨14585238870, 14588631682, 47738724642, 47750369649, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212051 := by decide +kernel

def plan : Schedule 14585238870 14588631682 47738724642 47750369649 :=
  .leaf slice bounds.1

end Direct300.S4101
