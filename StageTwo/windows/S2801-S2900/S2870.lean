import Direct300.Schedule

namespace Direct300.S2870

def slice : Slice := ⟨10377335773, 10380782988, 33403718034, 33415363045, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215451 := by decide +kernel

def plan : Schedule 10377335773 10380782988 33403718034 33415363045 :=
  .leaf slice bounds.1

end Direct300.S2870
