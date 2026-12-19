import Direct300.Schedule

namespace Direct300.S0218

def slice : Slice := ⟨893933821, 897835919, 2528673298, 2540333565, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 243882 := by decide +kernel

def plan : Schedule 893933821 897835919 2528673298 2540333565 :=
  .leaf slice bounds.1

end Direct300.S0218
