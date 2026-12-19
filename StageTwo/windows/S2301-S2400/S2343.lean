import Direct300.Schedule

namespace Direct300.S2343

def slice : Slice := ⟨8552594137, 8556073043, 27266798066, 27278443074, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217432 := by decide +kernel

def plan : Schedule 8552594137 8556073043 27266798066 27278443074 :=
  .leaf slice bounds.1

end Direct300.S2343
