import Direct300.Schedule

namespace Direct300.S2843

def slice : Slice := ⟨10284240511, 10287689190, 33089302780, 33100947790, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215543 := by decide +kernel

def plan : Schedule 10284240511 10287689190 33089302780 33100947790 :=
  .leaf slice bounds.1

end Direct300.S2843
