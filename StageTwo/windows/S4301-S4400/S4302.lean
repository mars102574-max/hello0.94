import Direct300.Schedule

namespace Direct300.S4302

def slice : Slice := ⟨15266471397, 15269857044, 50079371537, 50091016547, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211603 := by decide +kernel

def plan : Schedule 15266471397 15269857044 50079371537 50091016547 :=
  .leaf slice bounds.1

end Direct300.S4302
