import Direct300.Schedule

namespace Direct300.S2891

def slice : Slice := ⟨10449715986, 10453162073, 33648263232, 33659908243, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215381 := by decide +kernel

def plan : Schedule 10449715986 10453162073 33648263232 33659908243 :=
  .leaf slice bounds.1

end Direct300.S2891
