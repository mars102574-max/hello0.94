import Direct300.Schedule

namespace Direct300.S7285

def slice : Slice := ⟨25239329884, 25242638266, 84813345756, 84824989705, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206774 := by decide +kernel

def plan : Schedule 25239329884 25242638266 84813345756 84824989705 :=
  .leaf slice bounds.1

end Direct300.S7285
