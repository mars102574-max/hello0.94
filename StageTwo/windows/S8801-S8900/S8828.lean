import Direct300.Schedule

namespace Direct300.S8828

def slice : Slice := ⟨30322446035, 30325727194, 102779959689, 102791603639, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205073 := by decide +kernel

def plan : Schedule 30322446035 30325727194 102779959689 102791603639 :=
  .leaf slice bounds.1

end Direct300.S8828
