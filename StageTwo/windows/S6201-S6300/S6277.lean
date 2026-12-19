import Direct300.Schedule

namespace Direct300.S6277

def slice : Slice := ⟨21893970250, 21897300041, 73076244754, 73087888703, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208112 := by decide +kernel

def plan : Schedule 21893970250 21897300041 73076244754 73087888703 :=
  .leaf slice bounds.1

end Direct300.S6277
