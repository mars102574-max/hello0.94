import Direct300.Schedule

namespace Direct300.S1264

def slice : Slice := ⟨4750858792, 4754437711, 14701832894, 14713477901, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 223683 := by decide +kernel

def plan : Schedule 4750858792 4754437711 14701832894 14713477901 :=
  .leaf slice bounds.1

end Direct300.S1264
