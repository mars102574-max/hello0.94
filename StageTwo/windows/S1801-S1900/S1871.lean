import Direct300.Schedule

namespace Direct300.S1871

def slice : Slice := ⟨6902425205, 6905939926, 21770353615, 21781998626, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219671 := by decide +kernel

def plan : Schedule 6902425205 6905939926 21770353615 21781998626 :=
  .leaf slice bounds.1

end Direct300.S1871
