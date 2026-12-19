import Direct300.Schedule

namespace Direct300.S2459

def slice : Slice := ⟨8955706389, 8959177695, 28617619161, 28629264171, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216957 := by decide +kernel

def plan : Schedule 8955706389 8959177695 28617619161 28629264171 :=
  .leaf slice bounds.1

end Direct300.S2459
