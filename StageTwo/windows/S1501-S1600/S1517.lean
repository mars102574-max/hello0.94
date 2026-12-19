import Direct300.Schedule

namespace Direct300.S1517

def slice : Slice := ⟨5652399995, 5655948765, 17648020276, 17659665288, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221799 := by decide +kernel

def plan : Schedule 5652399995 5655948765 17648020276 17659665288 :=
  .leaf slice bounds.1

end Direct300.S1517
