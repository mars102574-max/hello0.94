import Direct300.Schedule

namespace Direct300.S5639

def slice : Slice := ⟨19764682992, 19768028360, 65647405035, 65659048983, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209086 := by decide +kernel

def plan : Schedule 19764682992 19768028360 65647405035 65659048983 :=
  .leaf slice bounds.1

end Direct300.S5639
