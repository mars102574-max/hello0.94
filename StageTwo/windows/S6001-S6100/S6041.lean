import Direct300.Schedule

namespace Direct300.S6041

def slice : Slice := ⟨21107486057, 21110821401, 70328272694, 70339916644, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208459 := by decide +kernel

def plan : Schedule 21107486057 21110821401 70328272694 70339916644 :=
  .leaf slice bounds.1

end Direct300.S6041
