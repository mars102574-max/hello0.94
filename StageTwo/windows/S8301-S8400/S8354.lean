import Direct300.Schedule

namespace Direct300.S8354

def slice : Slice := ⟨28765348300, 28768637235, 97260727670, 97272371620, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205559 := by decide +kernel

def plan : Schedule 28765348300 28768637235 97260727670 97272371620 :=
  .leaf slice bounds.1

end Direct300.S8354
