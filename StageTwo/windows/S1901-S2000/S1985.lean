import Direct300.Schedule

namespace Direct300.S1985

def slice : Slice := ⟨7302561578, 7306066813, 23097884690, 23109529701, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219078 := by decide +kernel

def plan : Schedule 7302561578 7306066813 23097884690 23109529701 :=
  .leaf slice bounds.1

end Direct300.S1985
