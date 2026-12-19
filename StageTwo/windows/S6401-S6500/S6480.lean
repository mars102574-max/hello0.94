import Direct300.Schedule

namespace Direct300.S6480

def slice : Slice := ⟨22569450737, 22572775930, 75439966482, 75451610432, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207825 := by decide +kernel

def plan : Schedule 22569450737 22572775930 75439966482 75451610432 :=
  .leaf slice bounds.1

end Direct300.S6480
