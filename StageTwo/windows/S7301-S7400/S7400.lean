import Direct300.Schedule

namespace Direct300.S7400

def slice : Slice := ⟨25619666014, 25622972160, 86152399938, 86164043886, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206635 := by decide +kernel

def plan : Schedule 25619666014 25622972160 86152399938 86164043886 :=
  .leaf slice bounds.1

end Direct300.S7400
