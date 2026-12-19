import Direct300.Schedule

namespace Direct300.S4466

def slice : Slice := ⟨15821230201, 15824609958, 51989052382, 52000696330, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211235 := by decide +kernel

def plan : Schedule 15821230201 15824609958 51989052382 52000696330 :=
  .leaf slice bounds.1

end Direct300.S4466
