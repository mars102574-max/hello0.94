import Direct300.Schedule

namespace Direct300.S6877

def slice : Slice := ⟨23887839694, 23891156329, 80062614399, 80074258346, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207290 := by decide +kernel

def plan : Schedule 23887839694 23891156329 80062614399 80074258346 :=
  .leaf slice bounds.1

end Direct300.S6877
