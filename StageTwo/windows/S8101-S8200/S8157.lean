import Direct300.Schedule

namespace Direct300.S8157

def slice : Slice := ⟨28117095653, 28120387961, 94966869636, 94978513585, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205770 := by decide +kernel

def plan : Schedule 28117095653 28120387961 94966869636 94978513585 :=
  .leaf slice bounds.1

end Direct300.S8157
