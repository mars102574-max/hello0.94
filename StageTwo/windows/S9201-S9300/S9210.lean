import Direct300.Schedule

namespace Direct300.S9210

def slice : Slice := ⟨31574707815, 31577983031, 107227948360, 107239592313, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 204701 := by decide +kernel

def plan : Schedule 31574707815 31577983031 107227948360 107239592313 :=
  .leaf slice bounds.1

end Direct300.S9210
