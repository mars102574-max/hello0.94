import Direct300.Schedule

namespace Direct300.S1184

def slice : Slice := ⟨4464148086, 4467733911, 13770362537, 13781994506, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224115 := by decide +kernel

def plan : Schedule 4464148086 4467733911 13770362537 13781994506 :=
  .leaf slice bounds.1

end Direct300.S1184
