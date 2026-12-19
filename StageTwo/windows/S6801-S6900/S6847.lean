import Direct300.Schedule

namespace Direct300.S6847

def slice : Slice := ⟨23788330906, 23791648169, 79713295916, 79724939865, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207329 := by decide +kernel

def plan : Schedule 23788330906 23791648169 79713295916 79724939865 :=
  .leaf slice bounds.1

end Direct300.S6847
