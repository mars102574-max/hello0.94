import Direct300.Schedule

namespace Direct300.S4752

def slice : Slice := ⟨16786512052, 16789882589, 55319221909, 55330865859, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210659 := by decide +kernel

def plan : Schedule 16786512052 16789882589 55319221909 55330865859 :=
  .leaf slice bounds.1

end Direct300.S4752
