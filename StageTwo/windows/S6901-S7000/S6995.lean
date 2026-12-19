import Direct300.Schedule

namespace Direct300.S6995

def slice : Slice := ⟨24279059475, 24282373670, 81436600425, 81448244375, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207138 := by decide +kernel

def plan : Schedule 24279059475 24282373670 81436600425 81448244375 :=
  .leaf slice bounds.1

end Direct300.S6995
