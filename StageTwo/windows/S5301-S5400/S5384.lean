import Direct300.Schedule

namespace Direct300.S5384

def slice : Slice := ⟨18910754915, 18914107052, 62678197934, 62689841884, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209509 := by decide +kernel

def plan : Schedule 18910754915 18914107052 62678197934 62689841884 :=
  .leaf slice bounds.1

end Direct300.S5384
