import Direct300.Schedule

namespace Direct300.S2751

def slice : Slice := ⟨9966726115, 9970179898, 32017961912, 32029606922, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215862 := by decide +kernel

def plan : Schedule 9966726115 9970179898 32017961912 32029606922 :=
  .leaf slice bounds.1

end Direct300.S2751
