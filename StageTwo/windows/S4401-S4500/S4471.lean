import Direct300.Schedule

namespace Direct300.S4471

def slice : Slice := ⟨15838128654, 15841508244, 52047272129, 52058916076, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211225 := by decide +kernel

def plan : Schedule 15838128654 15841508244 52047272129 52058916076 :=
  .leaf slice bounds.1

end Direct300.S4471
