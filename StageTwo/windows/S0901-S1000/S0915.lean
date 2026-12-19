import Direct300.Schedule

namespace Direct300.S0915

def slice : Slice := ⟨3493947682, 3497577122, 10641362711, 10652994680, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226840 := by decide +kernel

def plan : Schedule 3493947682 3497577122 10641362711 10652994680 :=
  .leaf slice bounds.1

end Direct300.S0915
