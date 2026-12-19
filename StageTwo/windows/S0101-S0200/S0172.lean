import Direct300.Schedule

namespace Direct300.S0172

def slice : Slice := ⟨713459812, 717405241, 1992559611, 2004208123, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 246590 := by decide +kernel

def plan : Schedule 713459812 717405241 1992559611 2004208123 :=
  .leaf slice bounds.1

end Direct300.S0172
