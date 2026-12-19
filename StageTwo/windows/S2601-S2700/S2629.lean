import Direct300.Schedule

namespace Direct300.S2629

def slice : Slice := ⟨9544933762, 9548394608, 30597270761, 30608915771, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216303 := by decide +kernel

def plan : Schedule 9544933762 9548394608 30597270761 30608915771 :=
  .leaf slice bounds.1

end Direct300.S2629
