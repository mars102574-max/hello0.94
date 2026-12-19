import Direct300.Schedule

namespace Direct300.S0258

def slice : Slice := ⟨1049354574, 1053223707, 2995083951, 3006744215, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 241821 := by decide +kernel

def plan : Schedule 1049354574 1053223707 2995083951 3006744215 :=
  .leaf slice bounds.1

end Direct300.S0258
