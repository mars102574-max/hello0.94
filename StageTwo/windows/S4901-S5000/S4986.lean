import Direct300.Schedule

namespace Direct300.S4986

def slice : Slice := ⟨17574382544, 17577745974, 58043906073, 58055550020, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210215 := by decide +kernel

def plan : Schedule 17574382544 17577745974 58043906073 58055550020 :=
  .leaf slice bounds.1

end Direct300.S4986
