import Direct300.Schedule

namespace Direct300.S0190

def slice : Slice := ⟨784304458, 788229910, 2202232854, 2213881369, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 245341 := by decide +kernel

def plan : Schedule 784304458 788229910 2202232854 2213881369 :=
  .leaf slice bounds.1

end Direct300.S0190
