import Direct300.Schedule

namespace Direct300.S0385

def slice : Slice := ⟨1535584056, 1539377045, 4475937769, 4487598033, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 237062 := by decide +kernel

def plan : Schedule 1535584056 1539377045 4475937769 4487598033 :=
  .leaf slice bounds.1

end Direct300.S0385
