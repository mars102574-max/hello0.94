import Direct300.Schedule

namespace Direct300.S2871

def slice : Slice := ⟨10380782988, 10384230149, 33415363045, 33427008054, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215448 := by decide +kernel

def plan : Schedule 10380782988 10384230149 33415363045 33427008054 :=
  .leaf slice bounds.1

end Direct300.S2871
