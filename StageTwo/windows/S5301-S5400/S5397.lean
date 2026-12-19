import Direct300.Schedule

namespace Direct300.S5397

def slice : Slice := ⟨18954330577, 18957682361, 62829569277, 62841213228, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209487 := by decide +kernel

def plan : Schedule 18954330577 18957682361 62829569277 62841213228 :=
  .leaf slice bounds.1

end Direct300.S5397
