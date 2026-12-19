import Direct300.Schedule

namespace Direct300.S0813

def slice : Slice := ⟨3122719193, 3126368981, 9454901809, 9466533779, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228112 := by decide +kernel

def plan : Schedule 3122719193 3126368981 9454901809 9466533779 :=
  .leaf slice bounds.1

end Direct300.S0813
