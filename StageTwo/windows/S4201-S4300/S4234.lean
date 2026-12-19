import Direct300.Schedule

namespace Direct300.S4234

def slice : Slice := ⟨15036165436, 15039553466, 49287510895, 49299155905, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211752 := by decide +kernel

def plan : Schedule 15036165436 15039553466 49287510895 49299155905 :=
  .leaf slice bounds.1

end Direct300.S4234
