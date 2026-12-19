import Direct300.Schedule

namespace Direct300.S2842

def slice : Slice := ⟨10280791778, 10284240511, 33077657772, 33089302780, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215546 := by decide +kernel

def plan : Schedule 10280791778 10284240511 33077657772 33089302780 :=
  .leaf slice bounds.1

end Direct300.S2842
