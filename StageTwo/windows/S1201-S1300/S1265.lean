import Direct300.Schedule

namespace Direct300.S1265

def slice : Slice := ⟨4754437711, 4758016499, 14713477901, 14725122912, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223675 := by decide +kernel

def plan : Schedule 4754437711 4758016499 14713477901 14725122912 :=
  .leaf slice bounds.1

end Direct300.S1265
