import Direct300.Schedule

namespace Direct300.S2293

def slice : Slice := ⟨8378562380, 8382044689, 26684547595, 26696192603, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217645 := by decide +kernel

def plan : Schedule 8378562380 8382044689 26684547595 26696192603 :=
  .leaf slice bounds.1

end Direct300.S2293
