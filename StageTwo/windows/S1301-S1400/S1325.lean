import Direct300.Schedule

namespace Direct300.S1325

def slice : Slice := ⟨4968935730, 4972506813, 15412178466, 15423823476, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223193 := by decide +kernel

def plan : Schedule 4968935730 4972506813 15412178466 15423823476 :=
  .leaf slice bounds.1

end Direct300.S1325
