import Direct300.Schedule

namespace Direct300.S2557

def slice : Slice := ⟨9295595320, 9299060503, 29758830083, 29770475092, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216574 := by decide +kernel

def plan : Schedule 9295595320 9299060503 29758830083 29770475092 :=
  .leaf slice bounds.1

end Direct300.S2557
