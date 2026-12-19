import Direct300.Schedule

namespace Direct300.S0851

def slice : Slice := ⟨3261263909, 3264905806, 9896916654, 9908548623, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227619 := by decide +kernel

def plan : Schedule 3261263909 3264905806 9896916654 9908548623 :=
  .leaf slice bounds.1

end Direct300.S0851
