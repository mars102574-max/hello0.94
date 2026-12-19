import Direct300.Schedule

namespace Direct300.S4078

def slice : Slice := ⟨14507194058, 14510587715, 47470889423, 47482534433, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212104 := by decide +kernel

def plan : Schedule 14507194058 14510587715 47470889423 47482534433 :=
  .leaf slice bounds.1

end Direct300.S4078
