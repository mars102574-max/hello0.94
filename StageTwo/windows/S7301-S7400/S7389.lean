import Direct300.Schedule

namespace Direct300.S7389

def slice : Slice := ⟨25583297133, 25586603491, 86024316494, 86035960442, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206648 := by decide +kernel

def plan : Schedule 25583297133 25586603491 86024316494 86035960442 :=
  .leaf slice bounds.1

end Direct300.S7389
