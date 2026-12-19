import Direct300.Schedule

namespace Direct300.S0807

def slice : Slice := ⟨3100815982, 3104467053, 9385109989, 9396741962, 11631973⟩

theorem bounds : slice.Valid ∧ slice.pages = 228192 := by decide +kernel

def plan : Schedule 3100815982 3104467053 9385109989 9396741962 :=
  .leaf slice bounds.1

end Direct300.S0807
