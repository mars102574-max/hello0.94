import Direct300.Schedule

namespace Direct300.S1326

def slice : Slice := ⟨4972506813, 4976077771, 15423823476, 15435468486, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223185 := by decide +kernel

def plan : Schedule 4972506813 4976077771 15423823476 15435468486 :=
  .leaf slice bounds.1

end Direct300.S1326
