import Direct300.Schedule

namespace Direct300.S6202

def slice : Slice := ⟨21644169945, 21647501476, 72202948549, 72214592498, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208221 := by decide +kernel

def plan : Schedule 21644169945 21647501476 72202948549 72214592498 :=
  .leaf slice bounds.1

end Direct300.S6202
