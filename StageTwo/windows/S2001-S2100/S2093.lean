import Direct300.Schedule

namespace Direct300.S2093

def slice : Slice := ⟨7680670189, 7684166968, 24355545710, 24367190717, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218549 := by decide +kernel

def plan : Schedule 7680670189 7684166968 24355545710 24367190717 :=
  .leaf slice bounds.1

end Direct300.S2093
