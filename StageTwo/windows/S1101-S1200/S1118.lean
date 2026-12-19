import Direct300.Schedule

namespace Direct300.S1118

def slice : Slice := ⟨4227164717, 4230760160, 13002652543, 13014284511, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224716 := by decide +kernel

def plan : Schedule 4227164717 4230760160 13002652543 13014284511 :=
  .leaf slice bounds.1

end Direct300.S1118
