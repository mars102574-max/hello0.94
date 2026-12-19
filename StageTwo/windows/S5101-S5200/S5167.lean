import Direct300.Schedule

namespace Direct300.S5167

def slice : Slice := ⟨18182687624, 18186045801, 60151460914, 60163104862, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209887 := by decide +kernel

def plan : Schedule 18182687624 18186045801 60151460914 60163104862 :=
  .leaf slice bounds.1

end Direct300.S5167
