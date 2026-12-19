import Direct300.Schedule

namespace Direct300.S2463

def slice : Slice := ⟨8969591231, 8973062282, 28664199198, 28675844208, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216941 := by decide +kernel

def plan : Schedule 8969591231 8973062282 28664199198 28675844208 :=
  .leaf slice bounds.1

end Direct300.S2463
