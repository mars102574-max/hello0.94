import Direct300.Schedule

namespace Direct300.S2566

def slice : Slice := ⟨9326779773, 9330244407, 29863635169, 29875280178, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216540 := by decide +kernel

def plan : Schedule 9326779773 9330244407 29863635169 29875280178 :=
  .leaf slice bounds.1

end Direct300.S2566
