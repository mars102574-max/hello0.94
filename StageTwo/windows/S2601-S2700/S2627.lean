import Direct300.Schedule

namespace Direct300.S2627

def slice : Slice := ⟨9538011893, 9541472857, 30573980744, 30585625752, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216311 := by decide +kernel

def plan : Schedule 9538011893 9541472857 30573980744 30585625752 :=
  .leaf slice bounds.1

end Direct300.S2627
