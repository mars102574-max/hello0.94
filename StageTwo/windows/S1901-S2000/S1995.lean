import Direct300.Schedule

namespace Direct300.S1995

def slice : Slice := ⟨7337610303, 7341114734, 23214334786, 23225979796, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219027 := by decide +kernel

def plan : Schedule 7337610303 7341114734 23214334786 23225979796 :=
  .leaf slice bounds.1

end Direct300.S1995
