import Direct300.Schedule

namespace Direct300.S6553

def slice : Slice := ⟨22812131540, 22815455117, 76289974791, 76301618739, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207724 := by decide +kernel

def plan : Schedule 22812131540 22815455117 76289974791 76301618739 :=
  .leaf slice bounds.1

end Direct300.S6553
