import Direct300.Schedule

namespace Direct300.S5133

def slice : Slice := ⟨18068492608, 18071851757, 59755566633, 59767210583, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209947 := by decide +kernel

def plan : Schedule 18068492608 18071851757 59755566633 59767210583 :=
  .leaf slice bounds.1

end Direct300.S5133
