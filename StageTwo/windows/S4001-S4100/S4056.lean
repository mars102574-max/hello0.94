import Direct300.Schedule

namespace Direct300.S4056

def slice : Slice := ⟨14432524274, 14435918743, 47214699216, 47226344226, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212155 := by decide +kernel

def plan : Schedule 14432524274 14435918743 47214699216 47226344226 :=
  .leaf slice bounds.1

end Direct300.S4056
