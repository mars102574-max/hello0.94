import Direct300.Schedule

namespace Direct300.S2509

def slice : Slice := ⟨9129194079, 9132662229, 29199869629, 29211514639, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216760 := by decide +kernel

def plan : Schedule 9129194079 9132662229 29199869629 29211514639 :=
  .leaf slice bounds.1

end Direct300.S2509
