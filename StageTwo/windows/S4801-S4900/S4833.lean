import Direct300.Schedule

namespace Direct300.S4833

def slice : Slice := ⟨17059425144, 17062793179, 56262381813, 56274025763, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210503 := by decide +kernel

def plan : Schedule 17059425144 17062793179 56262381813 56274025763 :=
  .leaf slice bounds.1

end Direct300.S4833
