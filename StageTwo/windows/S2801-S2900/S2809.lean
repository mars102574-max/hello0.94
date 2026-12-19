import Direct300.Schedule

namespace Direct300.S2809

def slice : Slice := ⟨10166952862, 10170403406, 32693372461, 32705017471, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215659 := by decide +kernel

def plan : Schedule 10166952862 10170403406 32693372461 32705017471 :=
  .leaf slice bounds.1

end Direct300.S2809
