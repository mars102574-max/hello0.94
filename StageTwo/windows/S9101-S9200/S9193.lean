import Direct300.Schedule

namespace Direct300.S9193

def slice : Slice := ⟨31519026829, 31522302303, 107030001221, 107041645171, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204718 := by decide +kernel

def plan : Schedule 31519026829 31522302303 107030001221 107041645171 :=
  .leaf slice bounds.1

end Direct300.S9193
