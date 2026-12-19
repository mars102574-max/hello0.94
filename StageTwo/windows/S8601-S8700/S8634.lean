import Direct300.Schedule

namespace Direct300.S8634

def slice : Slice := ⟨29685597560, 29688881845, 100521033503, 100532677452, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205268 := by decide +kernel

def plan : Schedule 29685597560 29688881845 100521033503 100532677452 :=
  .leaf slice bounds.1

end Direct300.S8634
