import Direct300.Schedule

namespace Direct300.S0250

def slice : Slice := ⟨1018374099, 1022249354, 2901801820, 2913462086, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 242204 := by decide +kernel

def plan : Schedule 1018374099 1022249354 2901801820 2913462086 :=
  .leaf slice bounds.1

end Direct300.S0250
