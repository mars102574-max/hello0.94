import Direct300.Schedule

namespace Direct300.S6284

def slice : Slice := ⟨21917278304, 21920607934, 73157752400, 73169396349, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208102 := by decide +kernel

def plan : Schedule 21917278304 21920607934 73157752400 73169396349 :=
  .leaf slice bounds.1

end Direct300.S6284
