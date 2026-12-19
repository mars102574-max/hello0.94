import Direct300.Schedule

namespace Direct300.S2504

def slice : Slice := ⟨9111852393, 9115320855, 29141644585, 29153289593, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216779 := by decide +kernel

def plan : Schedule 9111852393 9115320855 29141644585 29153289593 :=
  .leaf slice bounds.1

end Direct300.S2504
