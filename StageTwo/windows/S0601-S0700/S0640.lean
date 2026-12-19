import Direct300.Schedule

namespace Direct300.S0640

def slice : Slice := ⟨2487820461, 2491512123, 7442571063, 7454203032, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230729 := by decide +kernel

def plan : Schedule 2487820461 2491512123 7442571063 7454203032 :=
  .leaf slice bounds.1

end Direct300.S0640
