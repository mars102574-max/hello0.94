import Direct300.Schedule

namespace Direct300.S2707

def slice : Slice := ⟨9814703409, 9818159699, 31505581497, 31517226506, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216019 := by decide +kernel

def plan : Schedule 9814703409 9818159699 31505581497 31517226506 :=
  .leaf slice bounds.1

end Direct300.S2707
