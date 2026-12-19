import Direct300.Schedule

namespace Direct300.S1102

def slice : Slice := ⟨4169617059, 4173214928, 12816541027, 12828172998, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224867 := by decide +kernel

def plan : Schedule 4169617059 4173214928 12816541027 12828172998 :=
  .leaf slice bounds.1

end Direct300.S1102
