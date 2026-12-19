import Direct300.Schedule

namespace Direct300.S2360

def slice : Slice := ⟨8611726417, 8615204184, 27464763227, 27476408237, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217361 := by decide +kernel

def plan : Schedule 8611726417 8615204184 27464763227 27476408237 :=
  .leaf slice bounds.1

end Direct300.S2360
