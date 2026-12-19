import Direct300.Schedule

namespace Direct300.S0852

def slice : Slice := ⟨3264905806, 3268547501, 9908548623, 9920180593, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227606 := by decide +kernel

def plan : Schedule 3264905806 3268547501 9908548623 9920180593 :=
  .leaf slice bounds.1

end Direct300.S0852
