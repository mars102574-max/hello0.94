import Direct300.Schedule

namespace Direct300.S7141

def slice : Slice := ⟨24762716654, 24766027891, 83136617040, 83148260991, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206953 := by decide +kernel

def plan : Schedule 24762716654 24766027891 83136617040 83148260991 :=
  .leaf slice bounds.1

end Direct300.S7141
