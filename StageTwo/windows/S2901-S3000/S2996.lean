import Direct300.Schedule

namespace Direct300.S2996

def slice : Slice := ⟨10811266636, 10814707212, 34870989222, 34882634233, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215036 := by decide +kernel

def plan : Schedule 10811266636 10814707212 34870989222 34882634233 :=
  .leaf slice bounds.1

end Direct300.S2996
