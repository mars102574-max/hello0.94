import Direct300.Schedule

namespace Direct300.S0469

def slice : Slice := ⟨1852016047, 1855763524, 5453504259, 5465136230, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 234218 := by decide +kernel

def plan : Schedule 1852016047 1855763524 5453504259 5465136230 :=
  .leaf slice bounds.1

end Direct300.S0469
