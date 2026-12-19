import Direct300.Schedule

namespace Direct300.S8633

def slice : Slice := ⟨29682313258, 29685597560, 100509389554, 100521033503, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205269 := by decide +kernel

def plan : Schedule 29682313258 29685597560 100509389554 100521033503 :=
  .leaf slice bounds.1

end Direct300.S8633
