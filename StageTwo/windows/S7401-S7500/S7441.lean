import Direct300.Schedule

namespace Direct300.S7441

def slice : Slice := ⟨25755202228, 25758507587, 86629801860, 86641445813, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206585 := by decide +kernel

def plan : Schedule 25755202228 25758507587 86629801860 86641445813 :=
  .leaf slice bounds.1

end Direct300.S7441
