import Direct300.Schedule

namespace Direct300.S8355

def slice : Slice := ⟨28768637235, 28771926153, 97272371620, 97284015570, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205558 := by decide +kernel

def plan : Schedule 28768637235 28771926153 97272371620 97284015570 :=
  .leaf slice bounds.1

end Direct300.S8355
