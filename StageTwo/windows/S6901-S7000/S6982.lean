import Direct300.Schedule

namespace Direct300.S6982

def slice : Slice := ⟨24235973074, 24239287535, 81285229086, 81296873033, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207154 := by decide +kernel

def plan : Schedule 24235973074 24239287535 81285229086 81296873033 :=
  .leaf slice bounds.1

end Direct300.S6982
