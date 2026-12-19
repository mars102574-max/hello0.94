import Direct300.Schedule

namespace Direct300.S8915

def slice : Slice := ⟨30607847524, 30611127305, 103792983288, 103804627237, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204987 := by decide +kernel

def plan : Schedule 30607847524 30611127305 103792983288 103804627237 :=
  .leaf slice bounds.1

end Direct300.S8915
