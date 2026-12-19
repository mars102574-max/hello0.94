import Direct300.Schedule

namespace Direct300.S2407

def slice : Slice := ⟨8775109831, 8778584495, 28012078669, 28023723679, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217167 := by decide +kernel

def plan : Schedule 8775109831 8778584495 28012078669 28023723679 :=
  .leaf slice bounds.1

end Direct300.S2407
