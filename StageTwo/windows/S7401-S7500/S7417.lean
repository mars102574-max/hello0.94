import Direct300.Schedule

namespace Direct300.S7417

def slice : Slice := ⟨25675867879, 25679173697, 86350347079, 86361991025, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206614 := by decide +kernel

def plan : Schedule 25675867879 25679173697 86350347079 86361991025 :=
  .leaf slice bounds.1

end Direct300.S7417
