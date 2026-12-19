import Direct300.Schedule

namespace Direct300.S9358

def slice : Slice := ⟨32059275175, 32062548159, 108951252872, 108962896822, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204562 := by decide +kernel

def plan : Schedule 32059275175 32062548159 108951252872 108962896822 :=
  .leaf slice bounds.1

end Direct300.S9358
