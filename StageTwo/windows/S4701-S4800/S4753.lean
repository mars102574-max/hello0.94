import Direct300.Schedule

namespace Direct300.S4753

def slice : Slice := ⟨16789882589, 16793253095, 55330865859, 55342509809, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210657 := by decide +kernel

def plan : Schedule 16789882589 16793253095 55330865859 55342509809 :=
  .leaf slice bounds.1

end Direct300.S4753
