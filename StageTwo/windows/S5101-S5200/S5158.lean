import Direct300.Schedule

namespace Direct300.S5158

def slice : Slice := ⟨18152462744, 18155821178, 60046665370, 60058309319, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209903 := by decide +kernel

def plan : Schedule 18152462744 18155821178 60046665370 60058309319 :=
  .leaf slice bounds.1

end Direct300.S5158
