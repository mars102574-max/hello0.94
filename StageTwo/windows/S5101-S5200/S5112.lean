import Direct300.Schedule

namespace Direct300.S5112

def slice : Slice := ⟨17997943848, 18001303601, 59511043696, 59522687647, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209985 := by decide +kernel

def plan : Schedule 17997943848 18001303601 59511043696 59522687647 :=
  .leaf slice bounds.1

end Direct300.S5112
