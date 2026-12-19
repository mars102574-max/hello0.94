import Direct300.Schedule

namespace Direct300.S1610

def slice : Slice := ⟨5981983306, 5985522350, 18731006156, 18742651164, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221191 := by decide +kernel

def plan : Schedule 5981983306 5985522350 18731006156 18742651164 :=
  .leaf slice bounds.1

end Direct300.S1610
