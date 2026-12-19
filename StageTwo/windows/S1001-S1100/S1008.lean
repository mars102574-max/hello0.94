import Direct300.Schedule

namespace Direct300.S1008

def slice : Slice := ⟨3830713056, 3834325995, 11723135884, 11734767853, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225809 := by decide +kernel

def plan : Schedule 3830713056 3834325995 11723135884 11734767853 :=
  .leaf slice bounds.1

end Direct300.S1008
