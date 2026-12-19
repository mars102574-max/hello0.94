import Direct300.Schedule

namespace Direct300.S2820

def slice : Slice := ⟨10204905812, 10208355750, 32821467563, 32833112573, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215622 := by decide +kernel

def plan : Schedule 10204905812 10208355750 32821467563 32833112573 :=
  .leaf slice bounds.1

end Direct300.S2820
