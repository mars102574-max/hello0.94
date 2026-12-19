import Direct300.Schedule

namespace Direct300.S2065

def slice : Slice := ⟨7582729316, 7586228241, 24029485446, 24041130453, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218683 := by decide +kernel

def plan : Schedule 7582729316 7586228241 24029485446 24041130453 :=
  .leaf slice bounds.1

end Direct300.S2065
