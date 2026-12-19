import Direct300.Schedule

namespace Direct300.S1614

def slice : Slice := ⟨5996138877, 5999677517, 18777586193, 18789231203, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221165 := by decide +kernel

def plan : Schedule 5996138877 5999677517 18777586193 18789231203 :=
  .leaf slice bounds.1

end Direct300.S1614
