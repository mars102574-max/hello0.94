import Direct300.Schedule

namespace Direct300.S2359

def slice : Slice := ⟨8608248583, 8611726417, 27453118217, 27464763227, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217365 := by decide +kernel

def plan : Schedule 8608248583 8611726417 27453118217 27464763227 :=
  .leaf slice bounds.1

end Direct300.S2359
