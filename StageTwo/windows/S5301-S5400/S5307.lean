import Direct300.Schedule

namespace Direct300.S5307

def slice : Slice := ⟨18652558172, 18655912422, 61781613830, 61793257780, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209641 := by decide +kernel

def plan : Schedule 18652558172 18655912422 61781613830 61793257780 :=
  .leaf slice bounds.1

end Direct300.S5307
