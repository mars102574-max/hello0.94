import Direct300.Schedule

namespace Direct300.S0564

def slice : Slice := ⟨2206407490, 2210121654, 6558541372, 6570173342, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232136 := by decide +kernel

def plan : Schedule 2206407490 2210121654 6558541372 6570173342 :=
  .leaf slice bounds.1

end Direct300.S0564
