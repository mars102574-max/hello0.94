import Direct300.Schedule

namespace Direct300.S0460

def slice : Slice := ⟨1818271146, 1822022156, 5348816531, 5360448502, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 234439 := by decide +kernel

def plan : Schedule 1818271146 1822022156 5348816531 5360448502 :=
  .leaf slice bounds.1

end Direct300.S0460
