import Direct300.Schedule

namespace Direct300.S4171

def slice : Slice := ⟨14822647921, 14826038195, 48553875302, 48565520308, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 211893 := by decide +kernel

def plan : Schedule 14822647921 14826038195 48553875302 48565520308 :=
  .leaf slice bounds.1

end Direct300.S4171
