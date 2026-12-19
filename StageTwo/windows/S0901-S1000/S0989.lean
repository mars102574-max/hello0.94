import Direct300.Schedule

namespace Direct300.S0989

def slice : Slice := ⟨3762034999, 3765651170, 11502128462, 11513760431, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226011 := by decide +kernel

def plan : Schedule 3762034999 3765651170 11502128462 11513760431 :=
  .leaf slice bounds.1

end Direct300.S0989
