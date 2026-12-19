import Direct300.Schedule

namespace Direct300.S8398

def slice : Slice := ⟨28910045461, 28913333654, 97773061442, 97784705392, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205513 := by decide +kernel

def plan : Schedule 28910045461 28913333654 97773061442 97784705392 :=
  .leaf slice bounds.1

end Direct300.S8398
