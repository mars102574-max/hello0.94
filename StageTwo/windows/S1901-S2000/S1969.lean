import Direct300.Schedule

namespace Direct300.S1969

def slice : Slice := ⟨7246466834, 7249973363, 22911564540, 22923209547, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219159 := by decide +kernel

def plan : Schedule 7246466834 7249973363 22911564540 22923209547 :=
  .leaf slice bounds.1

end Direct300.S1969
