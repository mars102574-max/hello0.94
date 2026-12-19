import Direct300.Schedule

namespace Direct300.S2168

def slice : Slice := ⟨7942720276, 7946211459, 25228921417, 25240566423, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 218199 := by decide +kernel

def plan : Schedule 7942720276 7946211459 25228921417 25240566423 :=
  .leaf slice bounds.1

end Direct300.S2168
