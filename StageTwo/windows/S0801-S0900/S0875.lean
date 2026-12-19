import Direct300.Schedule

namespace Direct300.S0875

def slice : Slice := ⟨3348614096, 3352251206, 10176083924, 10187715894, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227320 := by decide +kernel

def plan : Schedule 3348614096 3352251206 10176083924 10187715894 :=
  .leaf slice bounds.1

end Direct300.S0875
