import Direct300.Schedule

namespace Direct300.S0177

def slice : Slice := ⟨733175342, 737114999, 2050802179, 2062450691, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 246229 := by decide +kernel

def plan : Schedule 733175342 737114999 2050802179 2062450691 :=
  .leaf slice bounds.1

end Direct300.S0177
