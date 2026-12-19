import Direct300.Schedule

namespace Direct300.S0830

def slice : Slice := ⟨3184736841, 3188383050, 9652645292, 9664277261, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227889 := by decide +kernel

def plan : Schedule 3184736841 3188383050 9652645292 9664277261 :=
  .leaf slice bounds.1

end Direct300.S0830
