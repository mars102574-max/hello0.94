import Direct300.Schedule

namespace Direct300.S0202

def slice : Slice := ⟨831373589, 835290788, 2342109037, 2353769306, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 244825 := by decide +kernel

def plan : Schedule 831373589 835290788 2342109037 2353769306 :=
  .leaf slice bounds.1

end Direct300.S0202
