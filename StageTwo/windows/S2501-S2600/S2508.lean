import Direct300.Schedule

namespace Direct300.S2508

def slice : Slice := ⟨9125725867, 9129194079, 29188224621, 29199869629, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216764 := by decide +kernel

def plan : Schedule 9125725867 9129194079 29188224621 29199869629 :=
  .leaf slice bounds.1

end Direct300.S2508
