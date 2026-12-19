import Direct300.Schedule

namespace Direct300.S2460

def slice : Slice := ⟨8959177695, 8962648937, 28629264171, 28640909178, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216953 := by decide +kernel

def plan : Schedule 8959177695 8962648937 28629264171 28640909178 :=
  .leaf slice bounds.1

end Direct300.S2460
