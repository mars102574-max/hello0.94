import Direct300.Schedule

namespace Direct300.S1915

def slice : Slice := ⟨7056992281, 7060503267, 22282734031, 22294379039, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219437 := by decide +kernel

def plan : Schedule 7056992281 7060503267 22282734031 22294379039 :=
  .leaf slice bounds.1

end Direct300.S1915
