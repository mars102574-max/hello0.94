import Direct300.Schedule

namespace Direct300.S4568

def slice : Slice := ⟨16165795051, 16169171448, 53176735221, 53188379169, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211025 := by decide +kernel

def plan : Schedule 16165795051 16169171448 53176735221 53188379169 :=
  .leaf slice bounds.1

end Direct300.S4568
