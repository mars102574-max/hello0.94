import Direct300.Schedule

namespace Direct300.S0841

def slice : Slice := ⟨3224833745, 3228477681, 9780596957, 9792228927, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227746 := by decide +kernel

def plan : Schedule 3224833745 3228477681 9780596957 9792228927 :=
  .leaf slice bounds.1

end Direct300.S0841
