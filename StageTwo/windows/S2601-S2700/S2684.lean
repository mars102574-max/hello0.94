import Direct300.Schedule

namespace Direct300.S2684

def slice : Slice := ⟨9735192816, 9738650435, 31237746281, 31249391291, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216102 := by decide +kernel

def plan : Schedule 9735192816 9738650435 31237746281 31249391291 :=
  .leaf slice bounds.1

end Direct300.S2684
