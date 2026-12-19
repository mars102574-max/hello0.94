import Direct300.Schedule

namespace Direct300.S4903

def slice : Slice := ⟨17295114038, 17298479947, 57077458269, 57089102218, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210370 := by decide +kernel

def plan : Schedule 17295114038 17298479947 57077458269 57089102218 :=
  .leaf slice bounds.1

end Direct300.S4903
