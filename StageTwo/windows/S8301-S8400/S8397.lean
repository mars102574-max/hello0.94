import Direct300.Schedule

namespace Direct300.S8397

def slice : Slice := ⟨28906757252, 28910045461, 97761417495, 97773061442, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205514 := by decide +kernel

def plan : Schedule 28906757252 28910045461 97761417495 97773061442 :=
  .leaf slice bounds.1

end Direct300.S8397
