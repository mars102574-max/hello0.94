import Direct300.Schedule

namespace Direct300.S0322

def slice : Slice := ⟨1295584458, 1299411068, 3741340992, 3753001257, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 239164 := by decide +kernel

def plan : Schedule 1295584458 1299411068 3741340992 3753001257 :=
  .leaf slice bounds.1

end Direct300.S0322
