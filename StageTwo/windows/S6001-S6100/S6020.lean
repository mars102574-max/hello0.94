import Direct300.Schedule

namespace Direct300.S6020

def slice : Slice := ⟨21037438273, 21040774123, 70083749755, 70095393705, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208491 := by decide +kernel

def plan : Schedule 21037438273 21040774123 70083749755 70095393705 :=
  .leaf slice bounds.1

end Direct300.S6020
