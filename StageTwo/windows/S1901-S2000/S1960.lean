import Direct300.Schedule

namespace Direct300.S1960

def slice : Slice := ⟨7214904403, 7218411667, 22806759454, 22818404466, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219204 := by decide +kernel

def plan : Schedule 7214904403 7218411667 22806759454 22818404466 :=
  .leaf slice bounds.1

end Direct300.S1960
