import Direct300.Schedule

namespace Direct300.S6355

def slice : Slice := ⟨22153625054, 22156953060, 73984472807, 73996116758, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208001 := by decide +kernel

def plan : Schedule 22153625054 22156953060 73984472807 73996116758 :=
  .leaf slice bounds.1

end Direct300.S6355
