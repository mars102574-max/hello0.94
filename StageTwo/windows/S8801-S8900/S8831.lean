import Direct300.Schedule

namespace Direct300.S8831

def slice : Slice := ⟨30332289464, 30335570576, 102814891535, 102826535487, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205070 := by decide +kernel

def plan : Schedule 30332289464 30335570576 102814891535 102826535487 :=
  .leaf slice bounds.1

end Direct300.S8831
