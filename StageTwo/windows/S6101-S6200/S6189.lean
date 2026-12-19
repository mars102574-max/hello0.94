import Direct300.Schedule

namespace Direct300.S6189

def slice : Slice := ⟨21600857916, 21604189751, 72051577205, 72063221155, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208240 := by decide +kernel

def plan : Schedule 21600857916 21604189751 72051577205 72063221155 :=
  .leaf slice bounds.1

end Direct300.S6189
