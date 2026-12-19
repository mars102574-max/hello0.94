import Direct300.Schedule

namespace Direct300.S0846

def slice : Slice := ⟨3243051377, 3246694290, 9838756806, 9850388775, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227683 := by decide +kernel

def plan : Schedule 3243051377 3246694290 9838756806 9850388775 :=
  .leaf slice bounds.1

end Direct300.S0846
