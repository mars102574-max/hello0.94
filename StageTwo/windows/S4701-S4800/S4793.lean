import Direct300.Schedule

namespace Direct300.S4793

def slice : Slice := ⟨16924678578, 16928047843, 55796623834, 55808267786, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210580 := by decide +kernel

def plan : Schedule 16924678578 16928047843 55796623834 55808267786 :=
  .leaf slice bounds.1

end Direct300.S4793
