import Direct300.Schedule

namespace Direct300.S5170

def slice : Slice := ⟨18192762071, 18196120163, 60186392762, 60198036711, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209881 := by decide +kernel

def plan : Schedule 18192762071 18196120163 60186392762 60198036711 :=
  .leaf slice bounds.1

end Direct300.S5170
