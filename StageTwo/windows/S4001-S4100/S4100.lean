import Direct300.Schedule

namespace Direct300.S4100

def slice : Slice := ⟨14581846021, 14585238870, 47727079633, 47738724642, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212054 := by decide +kernel

def plan : Schedule 14581846021 14585238870 47727079633 47738724642 :=
  .leaf slice bounds.1

end Direct300.S4100
