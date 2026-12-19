import Direct300.Schedule

namespace Direct300.S8619

def slice : Slice := ⟨29636331319, 29639615850, 100346374262, 100358018214, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205284 := by decide +kernel

def plan : Schedule 29636331319 29639615850 100346374262 100358018214 :=
  .leaf slice bounds.1

end Direct300.S8619
