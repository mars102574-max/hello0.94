import Direct300.Schedule

namespace Direct300.S6283

def slice : Slice := ⟨21913948651, 21917278304, 73146108449, 73157752400, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208104 := by decide +kernel

def plan : Schedule 21913948651 21917278304 73146108449 73157752400 :=
  .leaf slice bounds.1

end Direct300.S6283
