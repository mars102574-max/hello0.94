import Direct300.Schedule

namespace Direct300.S6779

def slice : Slice := ⟨23562707623, 23566026320, 78921507355, 78933151303, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207419 := by decide +kernel

def plan : Schedule 23562707623 23566026320 78921507355 78933151303 :=
  .leaf slice bounds.1

end Direct300.S6779
