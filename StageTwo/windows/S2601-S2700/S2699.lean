import Direct300.Schedule

namespace Direct300.S2699

def slice : Slice := ⟨9787051015, 9790507766, 31412421421, 31424066431, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216047 := by decide +kernel

def plan : Schedule 9787051015 9790507766 31412421421 31424066431 :=
  .leaf slice bounds.1

end Direct300.S2699
