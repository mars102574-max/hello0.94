import Direct300.Schedule

namespace Direct300.S8967

def slice : Slice := ⟨30778375300, 30781654265, 104398468654, 104410112605, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204936 := by decide +kernel

def plan : Schedule 30778375300 30781654265 104398468654 104410112605 :=
  .leaf slice bounds.1

end Direct300.S8967
