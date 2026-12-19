import Direct300.Schedule

namespace Direct300.S0588

def slice : Slice := ⟨2295461111, 2299167828, 6837708642, 6849340612, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231670 := by decide +kernel

def plan : Schedule 2295461111 2299167828 6837708642 6849340612 :=
  .leaf slice bounds.1

end Direct300.S0588
