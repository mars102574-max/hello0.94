import Direct300.Schedule

namespace Direct300.S1340

def slice : Slice := ⟨5022488878, 5026058094, 15586853608, 15598498617, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223076 := by decide +kernel

def plan : Schedule 5022488878 5026058094 15586853608 15598498617 :=
  .leaf slice bounds.1

end Direct300.S1340
