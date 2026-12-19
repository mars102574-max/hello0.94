import Direct300.Schedule

namespace Direct300.S9232

def slice : Slice := ⟨31646759039, 31650033920, 107484115248, 107495759198, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204681 := by decide +kernel

def plan : Schedule 31646759039 31650033920 107484115248 107495759198 :=
  .leaf slice bounds.1

end Direct300.S9232
