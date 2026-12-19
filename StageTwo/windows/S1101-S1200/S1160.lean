import Direct300.Schedule

namespace Direct300.S1160

def slice : Slice := ⟨4378045578, 4381634831, 13491195266, 13502827234, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224329 := by decide +kernel

def plan : Schedule 4378045578 4381634831 13491195266 13502827234 :=
  .leaf slice bounds.1

end Direct300.S1160
