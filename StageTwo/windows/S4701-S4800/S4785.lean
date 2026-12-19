import Direct300.Schedule

namespace Direct300.S4785

def slice : Slice := ⟨16897723349, 16901092861, 55703472241, 55715116191, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210595 := by decide +kernel

def plan : Schedule 16897723349 16901092861 55703472241 55715116191 :=
  .leaf slice bounds.1

end Direct300.S4785
