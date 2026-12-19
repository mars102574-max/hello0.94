import Direct300.Schedule

namespace Direct300.S1887

def slice : Slice := ⟨6958650451, 6962163803, 21956673765, 21968318775, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219585 := by decide +kernel

def plan : Schedule 6958650451 6962163803 21956673765 21968318775 :=
  .leaf slice bounds.1

end Direct300.S1887
