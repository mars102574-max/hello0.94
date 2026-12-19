import Direct300.Schedule

namespace Direct300.S5309

def slice : Slice := ⟨18659266644, 18662620839, 61804901728, 61816545679, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209638 := by decide +kernel

def plan : Schedule 18659266644 18662620839 61804901728 61816545679 :=
  .leaf slice bounds.1

end Direct300.S5309
