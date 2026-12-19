import Direct300.Schedule

namespace Direct300.S0528

def slice : Slice := ⟨2072480984, 2076206995, 6139790467, 6151422437, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232876 := by decide +kernel

def plan : Schedule 2072480984 2076206995 6139790467 6151422437 :=
  .leaf slice bounds.1

end Direct300.S0528
