import Direct300.Schedule

namespace Direct300.S1086

def slice : Slice := ⟨4112030274, 4115630606, 12630429515, 12642061483, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225021 := by decide +kernel

def plan : Schedule 4112030274 4115630606 12630429515 12642061483 :=
  .leaf slice bounds.1

end Direct300.S1086
