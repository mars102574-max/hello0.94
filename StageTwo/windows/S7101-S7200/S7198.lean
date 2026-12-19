import Direct300.Schedule

namespace Direct300.S7198

def slice : Slice := ⟨24951425247, 24954735346, 83800322158, 83811966106, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206882 := by decide +kernel

def plan : Schedule 24951425247 24954735346 83800322158 83811966106 :=
  .leaf slice bounds.1

end Direct300.S7198
