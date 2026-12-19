import Direct300.Schedule

namespace Direct300.S6229

def slice : Slice := ⟨21734113097, 21737443999, 72517335182, 72528979131, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208182 := by decide +kernel

def plan : Schedule 21734113097 21737443999 72517335182 72528979131 :=
  .leaf slice bounds.1

end Direct300.S6229
