import Direct300.Schedule

namespace Direct300.S2995

def slice : Slice := ⟨10807826009, 10811266636, 34859344214, 34870989222, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215040 := by decide +kernel

def plan : Schedule 10807826009 10811266636 34859344214 34870989222 :=
  .leaf slice bounds.1

end Direct300.S2995
