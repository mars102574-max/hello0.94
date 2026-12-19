import Direct300.Schedule

namespace Direct300.S5345

def slice : Slice := ⟨18780000275, 18783353478, 62224083910, 62235727859, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209576 := by decide +kernel

def plan : Schedule 18780000275 18783353478 62224083910 62235727859 :=
  .leaf slice bounds.1

end Direct300.S5345
