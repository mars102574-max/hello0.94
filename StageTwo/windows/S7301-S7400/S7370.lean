import Direct300.Schedule

namespace Direct300.S7370

def slice : Slice := ⟨25520472651, 25523779377, 85803081455, 85814725404, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206671 := by decide +kernel

def plan : Schedule 25520472651 25523779377 85803081455 85814725404 :=
  .leaf slice bounds.1

end Direct300.S7370
