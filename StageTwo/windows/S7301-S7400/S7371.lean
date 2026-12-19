import Direct300.Schedule

namespace Direct300.S7371

def slice : Slice := ⟨25523779377, 25527086083, 85814725404, 85826369352, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206670 := by decide +kernel

def plan : Schedule 25523779377 25527086083 85814725404 85826369352 :=
  .leaf slice bounds.1

end Direct300.S7371
