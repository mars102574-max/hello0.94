import Direct300.Schedule

namespace Direct300.S0516

def slice : Slice := ⟨2027742012, 2031472168, 6000206832, 6011838800, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 233135 := by decide +kernel

def plan : Schedule 2027742012 2031472168 6000206832 6011838800 :=
  .leaf slice bounds.1

end Direct300.S0516
