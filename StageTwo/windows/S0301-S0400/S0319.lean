import Direct300.Schedule

namespace Direct300.S0319

def slice : Slice := ⟨1284101076, 1287929464, 3706360193, 3718020459, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 239275 := by decide +kernel

def plan : Schedule 1284101076 1287929464 3706360193 3718020459 :=
  .leaf slice bounds.1

end Direct300.S0319
