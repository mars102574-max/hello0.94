import Direct300.Schedule

namespace Direct300.S1522

def slice : Slice := ⟨5670142762, 5673690992, 17706245325, 17717890334, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221765 := by decide +kernel

def plan : Schedule 5670142762 5673690992 17706245325 17717890334 :=
  .leaf slice bounds.1

end Direct300.S1522
