import Direct300.Schedule

namespace Direct300.S2292

def slice : Slice := ⟨8375080002, 8378562380, 26672902586, 26684547595, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217649 := by decide +kernel

def plan : Schedule 8375080002 8378562380 26672902586 26684547595 :=
  .leaf slice bounds.1

end Direct300.S2292
