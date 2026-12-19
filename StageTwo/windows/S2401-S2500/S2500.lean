import Direct300.Schedule

namespace Direct300.S2500

def slice : Slice := ⟨9097977917, 9101446630, 29095064546, 29106709556, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216795 := by decide +kernel

def plan : Schedule 9097977917 9101446630 29095064546 29106709556 :=
  .leaf slice bounds.1

end Direct300.S2500
