import Direct300.Schedule

namespace Direct300.S1288

def slice : Slice := ⟨4836716716, 4840292504, 14981313118, 14992958128, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223487 := by decide +kernel

def plan : Schedule 4836716716 4840292504 14981313118 14992958128 :=
  .leaf slice bounds.1

end Direct300.S1288
