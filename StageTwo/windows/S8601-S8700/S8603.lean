import Direct300.Schedule

namespace Direct300.S8603

def slice : Slice := ⟨29583776609, 29587061401, 100160071071, 100171715021, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205300 := by decide +kernel

def plan : Schedule 29583776609 29587061401 100160071071 100171715021 :=
  .leaf slice bounds.1

end Direct300.S8603
