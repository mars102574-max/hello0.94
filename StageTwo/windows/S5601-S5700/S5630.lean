import Direct300.Schedule

namespace Direct300.S5630

def slice : Slice := ⟨19734573514, 19737919115, 65542609490, 65554253439, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209101 := by decide +kernel

def plan : Schedule 19734573514 19737919115 65542609490 65554253439 :=
  .leaf slice bounds.1

end Direct300.S5630
