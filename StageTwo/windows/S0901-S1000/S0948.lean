import Direct300.Schedule

namespace Direct300.S0948

def slice : Slice := ⟨3613621658, 3617245041, 11025217708, 11036849676, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226462 := by decide +kernel

def plan : Schedule 3613621658 3617245041 11025217708 11036849676 :=
  .leaf slice bounds.1

end Direct300.S0948
