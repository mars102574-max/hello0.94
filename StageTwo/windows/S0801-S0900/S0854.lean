import Direct300.Schedule

namespace Direct300.S0854

def slice : Slice := ⟨3272188994, 3275830285, 9931812563, 9943444533, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227581 := by decide +kernel

def plan : Schedule 3272188994 3275830285 9931812563 9943444533 :=
  .leaf slice bounds.1

end Direct300.S0854
