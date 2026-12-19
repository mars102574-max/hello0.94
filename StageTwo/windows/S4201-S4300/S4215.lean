import Direct300.Schedule

namespace Direct300.S4215

def slice : Slice := ⟨14971786146, 14975174849, 49066255717, 49077900726, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211794 := by decide +kernel

def plan : Schedule 14971786146 14975174849 49066255717 49077900726 :=
  .leaf slice bounds.1

end Direct300.S4215
