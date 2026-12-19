import Direct300.Schedule

namespace Direct300.S1792

def slice : Slice := ⟨6624486394, 6628008066, 20850397870, 20862042881, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220105 := by decide +kernel

def plan : Schedule 6624486394 6628008066 20850397870 20862042881 :=
  .leaf slice bounds.1

end Direct300.S1792
