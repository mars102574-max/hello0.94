import Direct300.Schedule

namespace Direct300.S2628

def slice : Slice := ⟨9541472857, 9544933762, 30585625752, 30597270761, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216307 := by decide +kernel

def plan : Schedule 9541472857 9544933762 30585625752 30597270761 :=
  .leaf slice bounds.1

end Direct300.S2628
