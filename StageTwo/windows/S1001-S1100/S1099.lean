import Direct300.Schedule

namespace Direct300.S1099

def slice : Slice := ⟨4158822536, 4162420864, 12781645118, 12793277090, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 224896 := by decide +kernel

def plan : Schedule 4158822536 4162420864 12781645118 12793277090 :=
  .leaf slice bounds.1

end Direct300.S1099
