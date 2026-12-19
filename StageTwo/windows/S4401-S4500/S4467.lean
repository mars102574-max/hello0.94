import Direct300.Schedule

namespace Direct300.S4467

def slice : Slice := ⟨15824609958, 15827989682, 52000696330, 52012340279, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211233 := by decide +kernel

def plan : Schedule 15824609958 15827989682 52000696330 52012340279 :=
  .leaf slice bounds.1

end Direct300.S4467
