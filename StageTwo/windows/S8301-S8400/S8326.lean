import Direct300.Schedule

namespace Direct300.S8326

def slice : Slice := ⟨28673251260, 28676540669, 96934697086, 96946341036, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205589 := by decide +kernel

def plan : Schedule 28673251260 28676540669 96934697086 96946341036 :=
  .leaf slice bounds.1

end Direct300.S8326
