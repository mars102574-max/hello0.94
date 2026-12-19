import Direct300.Schedule

namespace Direct300.S0497

def slice : Slice := ⟨1956801621, 1960538563, 5779199409, 5790831378, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233559 := by decide +kernel

def plan : Schedule 1956801621 1960538563 5779199409 5790831378 :=
  .leaf slice bounds.1

end Direct300.S0497
