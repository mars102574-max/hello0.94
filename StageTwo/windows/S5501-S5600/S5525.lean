import Direct300.Schedule

namespace Direct300.S5525

def slice : Slice := ⟨19383140068, 19386488420, 64319994802, 64331638750, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209272 := by decide +kernel

def plan : Schedule 19383140068 19386488420 64319994802 64331638750 :=
  .leaf slice bounds.1

end Direct300.S5525
