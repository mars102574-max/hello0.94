import Direct300.Schedule

namespace Direct300.S6389

def slice : Slice := ⟨22266764507, 22270091742, 74380367086, 74392011038, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207953 := by decide +kernel

def plan : Schedule 22266764507 22270091742 74380367086 74392011038 :=
  .leaf slice bounds.1

end Direct300.S6389
