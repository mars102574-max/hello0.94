import Direct300.Schedule

namespace Direct300.S0874

def slice : Slice := ⟨3344976790, 3348614096, 10164451955, 10176083924, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227332 := by decide +kernel

def plan : Schedule 3344976790 3348614096 10164451955 10176083924 :=
  .leaf slice bounds.1

end Direct300.S0874
