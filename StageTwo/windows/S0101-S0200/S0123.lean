import Direct300.Schedule

namespace Direct300.S0123

def slice : Slice := ⟨518516853, 522531107, 1421782447, 1433430958, 11648511⟩

theorem bounds : slice.Valid ∧ slice.pages = 250891 := by decide +kernel

def plan : Schedule 518516853 522531107 1421782447 1433430958 :=
  .leaf slice bounds.1

end Direct300.S0123
