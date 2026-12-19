import Direct300.Schedule

namespace Direct300.S5308

def slice : Slice := ⟨18655912422, 18659266644, 61793257780, 61804901728, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209639 := by decide +kernel

def plan : Schedule 18655912422 18659266644 61793257780 61804901728 :=
  .leaf slice bounds.1

end Direct300.S5308
