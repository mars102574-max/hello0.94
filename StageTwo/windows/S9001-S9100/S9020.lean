import Direct300.Schedule

namespace Direct300.S9020

def slice : Slice := ⟨30952138896, 30955417033, 105015597975, 105027241923, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204884 := by decide +kernel

def plan : Schedule 30952138896 30955417033 105015597975 105027241923 :=
  .leaf slice bounds.1

end Direct300.S9020
