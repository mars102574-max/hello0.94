import Direct300.Schedule

namespace Direct300.S0327

def slice : Slice := ⟨1314711645, 1318535332, 3799642325, 3811302588, 11660263⟩

theorem bounds : slice.Valid ∧ slice.pages = 238981 := by decide +kernel

def plan : Schedule 1314711645 1318535332 3799642325 3811302588 :=
  .leaf slice bounds.1

end Direct300.S0327
