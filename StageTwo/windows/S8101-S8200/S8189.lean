import Direct300.Schedule

namespace Direct300.S8189

def slice : Slice := ⟨28222440916, 28225732670, 95339476018, 95351119967, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205735 := by decide +kernel

def plan : Schedule 28222440916 28225732670 95339476018 95351119967 :=
  .leaf slice bounds.1

end Direct300.S8189
