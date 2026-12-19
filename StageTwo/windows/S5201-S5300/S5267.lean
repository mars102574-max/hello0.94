import Direct300.Schedule

namespace Direct300.S5267

def slice : Slice := ⟨18518365443, 18521720803, 61315855854, 61327499802, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209710 := by decide +kernel

def plan : Schedule 18518365443 18521720803 61315855854 61327499802 :=
  .leaf slice bounds.1

end Direct300.S5267
