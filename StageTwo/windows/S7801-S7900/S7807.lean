import Direct300.Schedule

namespace Direct300.S7807

def slice : Slice := ⟨26963705398, 26967003923, 90891487346, 90903131296, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206158 := by decide +kernel

def plan : Schedule 26963705398 26967003923 90891487346 90903131296 :=
  .leaf slice bounds.1

end Direct300.S7807
