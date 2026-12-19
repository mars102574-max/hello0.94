import Direct300.Schedule

namespace Direct300.S2722

def slice : Slice := ⟨9866541739, 9869997170, 31680256639, 31691901649, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215965 := by decide +kernel

def plan : Schedule 9866541739 9869997170 31680256639 31691901649 :=
  .leaf slice bounds.1

end Direct300.S2722
