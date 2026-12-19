import Direct300.Schedule

namespace Direct300.S4191

def slice : Slice := ⟨14890446599, 14893836157, 48786775491, 48798420500, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211848 := by decide +kernel

def plan : Schedule 14890446599 14893836157 48786775491 48798420500 :=
  .leaf slice bounds.1

end Direct300.S4191
