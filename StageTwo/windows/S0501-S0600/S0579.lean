import Direct300.Schedule

namespace Direct300.S0579

def slice : Slice := ⟨2262086927, 2265796397, 6733020918, 6744652887, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 231842 := by decide +kernel

def plan : Schedule 2262086927 2265796397 6733020918 6744652887 :=
  .leaf slice bounds.1

end Direct300.S0579
