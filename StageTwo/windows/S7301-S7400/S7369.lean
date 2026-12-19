import Direct300.Schedule

namespace Direct300.S7369

def slice : Slice := ⟨25517165906, 25520472651, 85791437506, 85803081455, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206672 := by decide +kernel

def plan : Schedule 25517165906 25520472651 85791437506 85803081455 :=
  .leaf slice bounds.1

end Direct300.S7369
