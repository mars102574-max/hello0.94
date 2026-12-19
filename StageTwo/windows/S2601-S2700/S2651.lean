import Direct300.Schedule

namespace Direct300.S2651

def slice : Slice := ⟨9621058704, 9624518250, 30853460970, 30865105978, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216222 := by decide +kernel

def plan : Schedule 9621058704 9624518250 30853460970 30865105978 :=
  .leaf slice bounds.1

end Direct300.S2651
