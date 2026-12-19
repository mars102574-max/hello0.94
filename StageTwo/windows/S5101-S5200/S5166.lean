import Direct300.Schedule

namespace Direct300.S5166

def slice : Slice := ⟨18179329418, 18182687624, 60139816966, 60151460914, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209888 := by decide +kernel

def plan : Schedule 18179329418 18182687624 60139816966 60151460914 :=
  .leaf slice bounds.1

end Direct300.S5166
