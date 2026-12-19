import Direct300.Schedule

namespace Direct300.S7493

def slice : Slice := ⟨25927055501, 25930359866, 87235287233, 87246931181, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206523 := by decide +kernel

def plan : Schedule 25927055501 25930359866 87235287233 87246931181 :=
  .leaf slice bounds.1

end Direct300.S7493
