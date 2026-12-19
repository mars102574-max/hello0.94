import Direct300.Schedule

namespace Direct300.S1533

def slice : Slice := ⟨5709167386, 5712714437, 17834340427, 17845985438, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221691 := by decide +kernel

def plan : Schedule 5709167386 5712714437 17834340427 17845985438 :=
  .leaf slice bounds.1

end Direct300.S1533
