import Direct300.Schedule

namespace Direct300.S0390

def slice : Slice := ⟨1554544179, 1558334763, 4534239100, 4545899366, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 236912 := by decide +kernel

def plan : Schedule 1554544179 1558334763 4534239100 4545899366 :=
  .leaf slice bounds.1

end Direct300.S0390
