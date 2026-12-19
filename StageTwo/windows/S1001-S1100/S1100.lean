import Direct300.Schedule

namespace Direct300.S1100

def slice : Slice := ⟨4162420864, 4166019038, 12793277090, 12804909058, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224886 := by decide +kernel

def plan : Schedule 4162420864 4166019038 12793277090 12804909058 :=
  .leaf slice bounds.1

end Direct300.S1100
