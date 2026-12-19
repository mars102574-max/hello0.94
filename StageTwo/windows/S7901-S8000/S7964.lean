import Direct300.Schedule

namespace Direct300.S7964

def slice : Slice := ⟨27481352643, 27484648343, 92719587402, 92731231352, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205982 := by decide +kernel

def plan : Schedule 27481352643 27484648343 92719587402 92731231352 :=
  .leaf slice bounds.1

end Direct300.S7964
