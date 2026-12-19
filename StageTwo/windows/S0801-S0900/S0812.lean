import Direct300.Schedule

namespace Direct300.S0812

def slice : Slice := ⟨3119069192, 3122719193, 9443269838, 9454901809, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228126 := by decide +kernel

def plan : Schedule 3119069192 3122719193 9443269838 9454901809 :=
  .leaf slice bounds.1

end Direct300.S0812
