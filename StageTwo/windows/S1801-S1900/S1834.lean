import Direct300.Schedule

namespace Direct300.S1834

def slice : Slice := ⟨6772319678, 6775837613, 21339488267, 21351133275, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219871 := by decide +kernel

def plan : Schedule 6772319678 6775837613 21339488267 21351133275 :=
  .leaf slice bounds.1

end Direct300.S1834
