import Direct300.Schedule

namespace Direct300.S4038

def slice : Slice := ⟨14371417485, 14374812622, 47005089048, 47016734055, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212197 := by decide +kernel

def plan : Schedule 14371417485 14374812622 47005089048 47016734055 :=
  .leaf slice bounds.1

end Direct300.S4038
