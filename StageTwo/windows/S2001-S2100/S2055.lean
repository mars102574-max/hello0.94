import Direct300.Schedule

namespace Direct300.S2055

def slice : Slice := ⟨7547735809, 7551235508, 23913035351, 23924680359, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218732 := by decide +kernel

def plan : Schedule 7547735809 7551235508 23913035351 23924680359 :=
  .leaf slice bounds.1

end Direct300.S2055
