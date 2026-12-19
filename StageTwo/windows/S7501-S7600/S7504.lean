import Direct300.Schedule

namespace Direct300.S7504

def slice : Slice := ⟨25963402474, 25966706630, 87363370676, 87375014625, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206510 := by decide +kernel

def plan : Schedule 25963402474 25966706630 87363370676 87375014625 :=
  .leaf slice bounds.1

end Direct300.S7504
