import Direct300.Schedule

namespace Direct300.S9128

def slice : Slice := ⟨31306088249, 31309364718, 106273144508, 106284788461, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 204780 := by decide +kernel

def plan : Schedule 31306088249 31309364718 106273144508 106284788461 :=
  .leaf slice bounds.1

end Direct300.S9128
