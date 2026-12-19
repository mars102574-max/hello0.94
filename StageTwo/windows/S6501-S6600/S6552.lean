import Direct300.Schedule

namespace Direct300.S6552

def slice : Slice := ⟨22808807940, 22812131540, 76278330839, 76289974791, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207725 := by decide +kernel

def plan : Schedule 22808807940 22812131540 76278330839 76289974791 :=
  .leaf slice bounds.1

end Direct300.S6552
