import Direct300.Schedule

namespace Direct300.S9211

def slice : Slice := ⟨31577983031, 31581258231, 107239592313, 107251236261, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204700 := by decide +kernel

def plan : Schedule 31577983031 31581258231 107239592313 107251236261 :=
  .leaf slice bounds.1

end Direct300.S9211
