import Direct300.Schedule

namespace Direct300.S0068

def slice : Slice := ⟨295021328, 299093938, 782475150, 793929425, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 254539 := by decide +kernel

def plan : Schedule 295021328 299093938 782475150 793929425 :=
  .leaf slice bounds.1

end Direct300.S0068
