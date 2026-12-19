import Direct300.Schedule

namespace Direct300.S8747

def slice : Slice := ⟨30056619088, 30059901543, 101836799786, 101848443735, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205154 := by decide +kernel

def plan : Schedule 30056619088 30059901543 101836799786 101848443735 :=
  .leaf slice bounds.1

end Direct300.S8747
