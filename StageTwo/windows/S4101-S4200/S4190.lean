import Direct300.Schedule

namespace Direct300.S4190

def slice : Slice := ⟨14887057005, 14890446599, 48775130479, 48786775491, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211850 := by decide +kernel

def plan : Schedule 14887057005 14890446599 48775130479 48786775491 :=
  .leaf slice bounds.1

end Direct300.S4190
