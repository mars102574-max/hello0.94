import Direct300.Schedule

namespace Direct300.S0391

def slice : Slice := ⟨1558334763, 1562124870, 4545899366, 4557559631, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 236882 := by decide +kernel

def plan : Schedule 1558334763 1562124870 4545899366 4557559631 :=
  .leaf slice bounds.1

end Direct300.S0391
