import Direct300.Schedule

namespace Direct300.S6911

def slice : Slice := ⟨24000593612, 24003909540, 80458508677, 80470152627, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207246 := by decide +kernel

def plan : Schedule 24000593612 24003909540 80458508677 80470152627 :=
  .leaf slice bounds.1

end Direct300.S6911
