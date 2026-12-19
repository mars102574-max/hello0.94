import Direct300.Schedule

namespace Direct300.S4656

def slice : Slice := ⟨16462794282, 16466167845, 54201402768, 54213046718, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210848 := by decide +kernel

def plan : Schedule 16462794282 16466167845 54201402768 54213046718 :=
  .leaf slice bounds.1

end Direct300.S4656
