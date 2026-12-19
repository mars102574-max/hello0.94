import Direct300.Schedule

namespace Direct300.S9230

def slice : Slice := ⟨31640209231, 31643484143, 107460827347, 107472471300, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 204682 := by decide +kernel

def plan : Schedule 31640209231 31643484143 107460827347 107472471300 :=
  .leaf slice bounds.1

end Direct300.S9230
