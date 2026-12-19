import Direct300.Schedule

namespace Direct300.S0683

def slice : Slice := ⟨2646318097, 2649998286, 7942745759, 7954377726, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 230012 := by decide +kernel

def plan : Schedule 2646318097 2649998286 7942745759 7954377726 :=
  .leaf slice bounds.1

end Direct300.S0683
