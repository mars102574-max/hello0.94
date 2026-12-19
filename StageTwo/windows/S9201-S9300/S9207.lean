import Direct300.Schedule

namespace Direct300.S9207

def slice : Slice := ⟨31564882079, 31568157339, 107193016515, 107204660461, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 204704 := by decide +kernel

def plan : Schedule 31564882079 31568157339 107193016515 107204660461 :=
  .leaf slice bounds.1

end Direct300.S9207
