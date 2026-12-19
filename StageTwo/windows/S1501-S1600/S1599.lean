import Direct300.Schedule

namespace Direct300.S1599

def slice : Slice := ⟨5943047116, 5946587279, 18602911050, 18614556062, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221261 := by decide +kernel

def plan : Schedule 5943047116 5946587279 18602911050 18614556062 :=
  .leaf slice bounds.1

end Direct300.S1599
