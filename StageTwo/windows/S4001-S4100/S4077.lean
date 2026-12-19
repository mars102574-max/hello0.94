import Direct300.Schedule

namespace Direct300.S4077

def slice : Slice := ⟨14503800365, 14507194058, 47459244416, 47470889423, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212106 := by decide +kernel

def plan : Schedule 14503800365 14507194058 47459244416 47470889423 :=
  .leaf slice bounds.1

end Direct300.S4077
