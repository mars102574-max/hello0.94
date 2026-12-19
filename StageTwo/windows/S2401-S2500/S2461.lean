import Direct300.Schedule

namespace Direct300.S2461

def slice : Slice := ⟨8962648937, 8966120116, 28640909178, 28652554189, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216949 := by decide +kernel

def plan : Schedule 8962648937 8966120116 28640909178 28652554189 :=
  .leaf slice bounds.1

end Direct300.S2461
