import Direct300.Schedule

namespace Direct300.S4178

def slice : Slice := ⟨14846379089, 14849769113, 48635390366, 48647035378, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211877 := by decide +kernel

def plan : Schedule 14846379089 14849769113 48635390366 48647035378 :=
  .leaf slice bounds.1

end Direct300.S4178
