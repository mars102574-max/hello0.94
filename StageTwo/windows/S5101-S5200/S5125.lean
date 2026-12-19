import Direct300.Schedule

namespace Direct300.S5125

def slice : Slice := ⟨18041618384, 18044977763, 59662415039, 59674058989, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209962 := by decide +kernel

def plan : Schedule 18041618384 18044977763 59662415039 59674058989 :=
  .leaf slice bounds.1

end Direct300.S5125
