import Direct300.Schedule

namespace Direct300.S6983

def slice : Slice := ⟨24239287535, 24242601977, 81296873033, 81308516985, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207153 := by decide +kernel

def plan : Schedule 24239287535 24242601977 81296873033 81308516985 :=
  .leaf slice bounds.1

end Direct300.S6983
