import Direct300.Schedule

namespace Direct300.S8124

def slice : Slice := ⟨28008439744, 28011732626, 94582619306, 94594263257, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205806 := by decide +kernel

def plan : Schedule 28008439744 28011732626 94582619306 94594263257 :=
  .leaf slice bounds.1

end Direct300.S8124
