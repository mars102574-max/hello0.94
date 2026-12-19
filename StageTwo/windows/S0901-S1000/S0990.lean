import Direct300.Schedule

namespace Direct300.S0990

def slice : Slice := ⟨3765651170, 3769267170, 11513760431, 11525392401, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226000 := by decide +kernel

def plan : Schedule 3765651170 3769267170 11513760431 11525392401 :=
  .leaf slice bounds.1

end Direct300.S0990
