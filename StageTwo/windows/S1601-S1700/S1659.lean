import Direct300.Schedule

namespace Direct300.S1659

def slice : Slice := ⟨6155278709, 6158812874, 19301611615, 19313256627, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220886 := by decide +kernel

def plan : Schedule 6155278709 6158812874 19301611615 19313256627 :=
  .leaf slice bounds.1

end Direct300.S1659
