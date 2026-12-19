import Direct300.Schedule

namespace Direct300.S5526

def slice : Slice := ⟨19386488420, 19389836746, 64331638750, 64343282698, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209271 := by decide +kernel

def plan : Schedule 19386488420 19389836746 64331638750 64343282698 :=
  .leaf slice bounds.1

end Direct300.S5526
