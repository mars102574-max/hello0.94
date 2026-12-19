import Direct300.Schedule

namespace Direct300.S6086

def slice : Slice := ⟨21257552820, 21260887087, 70852250417, 70863894366, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208392 := by decide +kernel

def plan : Schedule 21257552820 21260887087 70852250417 70863894366 :=
  .leaf slice bounds.1

end Direct300.S6086
