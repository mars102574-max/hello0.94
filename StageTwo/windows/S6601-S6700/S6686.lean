import Direct300.Schedule

namespace Direct300.S6686

def slice : Slice := ⟨23253975651, 23257296334, 77838620062, 77850264009, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207543 := by decide +kernel

def plan : Schedule 23253975651 23257296334 77838620062 77850264009 :=
  .leaf slice bounds.1

end Direct300.S6686
