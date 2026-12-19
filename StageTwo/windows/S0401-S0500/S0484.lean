import Direct300.Schedule

namespace Direct300.S0484

def slice : Slice := ⟨1908187867, 1911929618, 5627983803, 5639615774, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 233860 := by decide +kernel

def plan : Schedule 1908187867 1911929618 5627983803 5639615774 :=
  .leaf slice bounds.1

end Direct300.S0484
