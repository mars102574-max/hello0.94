import Direct300.Schedule

namespace Direct300.S5958

def slice : Slice := ⟨20830568321, 20833905674, 69361824893, 69373468842, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208585 := by decide +kernel

def plan : Schedule 20830568321 20833905674 69361824893 69373468842 :=
  .leaf slice bounds.1

end Direct300.S5958
