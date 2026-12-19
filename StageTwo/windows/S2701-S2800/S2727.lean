import Direct300.Schedule

namespace Direct300.S2727

def slice : Slice := ⟨9883818321, 9887273466, 31738481687, 31750126695, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215947 := by decide +kernel

def plan : Schedule 9883818321 9887273466 31738481687 31750126695 :=
  .leaf slice bounds.1

end Direct300.S2727
