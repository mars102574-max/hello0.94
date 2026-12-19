import Direct300.Schedule

namespace Direct300.S1854

def slice : Slice := ⟨6842661761, 6846177950, 21572388457, 21584033466, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219762 := by decide +kernel

def plan : Schedule 6842661761 6846177950 21572388457 21584033466 :=
  .leaf slice bounds.1

end Direct300.S1854
