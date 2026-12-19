import Direct300.Schedule

namespace Direct300.S7440

def slice : Slice := ⟨25751896851, 25755202228, 86618157912, 86629801860, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206587 := by decide +kernel

def plan : Schedule 25751896851 25755202228 86618157912 86629801860 :=
  .leaf slice bounds.1

end Direct300.S7440
