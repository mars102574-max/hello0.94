import Direct300.Schedule

namespace Direct300.S6071

def slice : Slice := ⟨21207535948, 21210870573, 70677591178, 70689235125, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208415 := by decide +kernel

def plan : Schedule 21207535948 21210870573 70677591178 70689235125 :=
  .leaf slice bounds.1

end Direct300.S6071
