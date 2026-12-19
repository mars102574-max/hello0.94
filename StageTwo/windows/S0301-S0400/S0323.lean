import Direct300.Schedule

namespace Direct300.S0323

def slice : Slice := ⟨1299411068, 1303237090, 3753001257, 3764661525, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 239127 := by decide +kernel

def plan : Schedule 1299411068 1303237090 3753001257 3764661525 :=
  .leaf slice bounds.1

end Direct300.S0323
