import Direct300.Schedule

namespace Direct300.S1101

def slice : Slice := ⟨4166019038, 4169617059, 12804909058, 12816541027, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224877 := by decide +kernel

def plan : Schedule 4166019038 4169617059 12804909058 12816541027 :=
  .leaf slice bounds.1

end Direct300.S1101
