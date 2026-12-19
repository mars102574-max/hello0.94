import Direct300.Schedule

namespace Direct300.S1959

def slice : Slice := ⟨7211397059, 7214904403, 22795114446, 22806759454, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219209 := by decide +kernel

def plan : Schedule 7211397059 7214904403 22795114446 22806759454 :=
  .leaf slice bounds.1

end Direct300.S1959
