import Direct300.Schedule

namespace Direct300.S7199

def slice : Slice := ⟨24954735346, 24958045425, 83811966106, 83823610055, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206880 := by decide +kernel

def plan : Schedule 24954735346 24958045425 83811966106 83823610055 :=
  .leaf slice bounds.1

end Direct300.S7199
