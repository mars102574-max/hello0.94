import Direct300.Schedule

namespace Direct300.S4806

def slice : Slice := ⟨16968476612, 16971845475, 55947995179, 55959639126, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210554 := by decide +kernel

def plan : Schedule 16968476612 16971845475 55947995179 55959639126 :=
  .leaf slice bounds.1

end Direct300.S4806
