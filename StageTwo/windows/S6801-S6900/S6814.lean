import Direct300.Schedule

namespace Direct300.S6814

def slice : Slice := ⟨23678849432, 23682167389, 79329045586, 79340689534, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207373 := by decide +kernel

def plan : Schedule 23678849432 23682167389 79329045586 79340689534 :=
  .leaf slice bounds.1

end Direct300.S6814
