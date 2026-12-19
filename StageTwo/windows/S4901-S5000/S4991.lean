import Direct300.Schedule

namespace Direct300.S4991

def slice : Slice := ⟨17591199400, 17594562682, 58102125819, 58113769766, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210206 := by decide +kernel

def plan : Schedule 17591199400 17594562682 58102125819 58113769766 :=
  .leaf slice bounds.1

end Direct300.S4991
