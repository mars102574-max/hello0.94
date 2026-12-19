import Direct300.Schedule

namespace Direct300.S7096

def slice : Slice := ⟨24613690222, 24617002364, 82612639317, 82624283268, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207009 := by decide +kernel

def plan : Schedule 24613690222 24617002364 82612639317 82624283268 :=
  .leaf slice bounds.1

end Direct300.S7096
