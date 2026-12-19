import Direct300.Schedule

namespace Direct300.S5805

def slice : Slice := ⟨20319663238, 20323004376, 67580300635, 67591944586, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208822 := by decide +kernel

def plan : Schedule 20319663238 20323004376 67580300635 67591944586 :=
  .leaf slice bounds.1

end Direct300.S5805
