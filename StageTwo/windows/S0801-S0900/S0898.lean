import Direct300.Schedule

namespace Direct300.S0898

def slice : Slice := ⟨3432218366, 3435851020, 10443619226, 10455251196, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227041 := by decide +kernel

def plan : Schedule 3432218366 3435851020 10443619226 10455251196 :=
  .leaf slice bounds.1

end Direct300.S0898
