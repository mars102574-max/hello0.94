import Direct300.Schedule

namespace Direct300.S7468

def slice : Slice := ⟨25844440179, 25847745020, 86944188497, 86955832444, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206553 := by decide +kernel

def plan : Schedule 25844440179 25847745020 86944188497 86955832444 :=
  .leaf slice bounds.1

end Direct300.S7468
