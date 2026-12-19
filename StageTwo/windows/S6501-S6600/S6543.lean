import Direct300.Schedule

namespace Direct300.S6543

def slice : Slice := ⟨22778894555, 22782218353, 76173535295, 76185179245, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207738 := by decide +kernel

def plan : Schedule 22778894555 22782218353 76173535295 76185179245 :=
  .leaf slice bounds.1

end Direct300.S6543
