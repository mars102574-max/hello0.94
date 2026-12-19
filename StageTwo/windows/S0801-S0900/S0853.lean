import Direct300.Schedule

namespace Direct300.S0853

def slice : Slice := ⟨3268547501, 3272188994, 9920180593, 9931812563, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227594 := by decide +kernel

def plan : Schedule 3268547501 3272188994 9920180593 9931812563 :=
  .leaf slice bounds.1

end Direct300.S0853
