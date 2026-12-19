import Direct300.Schedule

namespace Direct300.S1532

def slice : Slice := ⟨5705620229, 5709167386, 17822695420, 17834340427, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221698 := by decide +kernel

def plan : Schedule 5705620229 5709167386 17822695420 17834340427 :=
  .leaf slice bounds.1

end Direct300.S1532
