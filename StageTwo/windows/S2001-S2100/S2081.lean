import Direct300.Schedule

namespace Direct300.S2081

def slice : Slice := ⟨7638702884, 7642200580, 24215805596, 24227450606, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218606 := by decide +kernel

def plan : Schedule 7638702884 7642200580 24215805596 24227450606 :=
  .leaf slice bounds.1

end Direct300.S2081
