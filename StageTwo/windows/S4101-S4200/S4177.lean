import Direct300.Schedule

namespace Direct300.S4177

def slice : Slice := ⟨14842989030, 14846379089, 48623745358, 48635390366, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211879 := by decide +kernel

def plan : Schedule 14842989030 14846379089 48623745358 48635390366 :=
  .leaf slice bounds.1

end Direct300.S4177
