import Direct300.Schedule

namespace Direct300.S1762

def slice : Slice := ⟨6518794098, 6522318497, 20501047589, 20512692598, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220275 := by decide +kernel

def plan : Schedule 6518794098 6522318497 20501047589 20512692598 :=
  .leaf slice bounds.1

end Direct300.S1762
