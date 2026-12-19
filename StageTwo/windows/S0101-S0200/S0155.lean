import Direct300.Schedule

namespace Direct300.S0155

def slice : Slice := ⟨646200962, 650167499, 1794534879, 1806183393, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 247909 := by decide +kernel

def plan : Schedule 646200962 650167499 1794534879 1806183393 :=
  .leaf slice bounds.1

end Direct300.S0155
