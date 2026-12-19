import Direct300.Schedule

namespace Direct300.S1073

def slice : Slice := ⟨4065211765, 4068814128, 12479213909, 12490845876, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 225148 := by decide +kernel

def plan : Schedule 4065211765 4068814128 12479213909 12490845876 :=
  .leaf slice bounds.1

end Direct300.S1073
