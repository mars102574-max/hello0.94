import Direct300.Schedule

namespace Direct300.S0392

def slice : Slice := ⟨1562124870, 1565914502, 4557559631, 4569219898, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 236852 := by decide +kernel

def plan : Schedule 1562124870 1565914502 4557559631 4569219898 :=
  .leaf slice bounds.1

end Direct300.S0392
