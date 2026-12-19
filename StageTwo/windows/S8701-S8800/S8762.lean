import Direct300.Schedule

namespace Direct300.S8762

def slice : Slice := ⟨30105854230, 30109136445, 102011459027, 102023102978, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205139 := by decide +kernel

def plan : Schedule 30105854230 30109136445 102011459027 102023102978 :=
  .leaf slice bounds.1

end Direct300.S8762
