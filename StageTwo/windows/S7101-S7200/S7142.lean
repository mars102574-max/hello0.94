import Direct300.Schedule

namespace Direct300.S7142

def slice : Slice := ⟨24766027891, 24769339107, 83148260991, 83159904939, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206951 := by decide +kernel

def plan : Schedule 24766027891 24769339107 83148260991 83159904939 :=
  .leaf slice bounds.1

end Direct300.S7142
