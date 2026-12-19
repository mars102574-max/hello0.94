import Direct300.Schedule

namespace Direct300.S2567

def slice : Slice := ⟨9330244407, 9333708980, 29875280178, 29886925187, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216536 := by decide +kernel

def plan : Schedule 9330244407 9333708980 29875280178 29886925187 :=
  .leaf slice bounds.1

end Direct300.S2567
