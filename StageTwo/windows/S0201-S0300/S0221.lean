import Direct300.Schedule

namespace Direct300.S0221

def slice : Slice := ⟨905637409, 909536812, 2563654097, 2575314366, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 243713 := by decide +kernel

def plan : Schedule 905637409 909536812 2563654097 2575314366 :=
  .leaf slice bounds.1

end Direct300.S0221
