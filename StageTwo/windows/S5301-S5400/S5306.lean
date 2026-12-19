import Direct300.Schedule

namespace Direct300.S5306

def slice : Slice := ⟨18649203895, 18652558172, 61769969882, 61781613830, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209643 := by decide +kernel

def plan : Schedule 18649203895 18652558172 61769969882 61781613830 :=
  .leaf slice bounds.1

end Direct300.S5306
