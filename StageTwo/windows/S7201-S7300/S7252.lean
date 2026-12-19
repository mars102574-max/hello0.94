import Direct300.Schedule

namespace Direct300.S7252

def slice : Slice := ⟨25130142254, 25133451285, 84429095423, 84440739373, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206815 := by decide +kernel

def plan : Schedule 25130142254 25133451285 84429095423 84440739373 :=
  .leaf slice bounds.1

end Direct300.S7252
