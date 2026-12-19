import Direct300.Schedule

namespace Direct300.S1730

def slice : Slice := ⟨6405964552, 6409491917, 20128407287, 20140052298, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220461 := by decide +kernel

def plan : Schedule 6405964552 6409491917 20128407287 20140052298 :=
  .leaf slice bounds.1

end Direct300.S1730
