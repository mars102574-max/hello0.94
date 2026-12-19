import Direct300.Schedule

namespace Direct300.S0549

def slice : Slice := ⟨2150656544, 2154375541, 6384061828, 6395693798, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232438 := by decide +kernel

def plan : Schedule 2150656544 2154375541 6384061828 6395693798 :=
  .leaf slice bounds.1

end Direct300.S0549
