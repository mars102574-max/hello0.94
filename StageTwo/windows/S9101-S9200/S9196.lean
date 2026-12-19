import Direct300.Schedule

namespace Direct300.S9196

def slice : Slice := ⟨31528853205, 31532128633, 107064933069, 107076577017, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204715 := by decide +kernel

def plan : Schedule 31528853205 31532128633 107064933069 107076577017 :=
  .leaf slice bounds.1

end Direct300.S9196
