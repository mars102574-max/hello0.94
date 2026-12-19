import Direct300.Schedule

namespace Direct300.S6629

def slice : Slice := ⟨23064660993, 23067982909, 77174914945, 77186558893, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207620 := by decide +kernel

def plan : Schedule 23064660993 23067982909 77174914945 77186558893 :=
  .leaf slice bounds.1

end Direct300.S6629
