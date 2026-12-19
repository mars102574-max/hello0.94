import Direct300.Schedule

namespace Direct300.S4372

def slice : Slice := ⟨15503382963, 15506765891, 50894521136, 50906165084, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211433 := by decide +kernel

def plan : Schedule 15503382963 15506765891 50894521136 50906165084 :=
  .leaf slice bounds.1

end Direct300.S4372
