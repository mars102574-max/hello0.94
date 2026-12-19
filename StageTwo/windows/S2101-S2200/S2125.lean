import Direct300.Schedule

namespace Direct300.S2125

def slice : Slice := ⟨7792529621, 7796023986, 24728186012, 24739831019, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218398 := by decide +kernel

def plan : Schedule 7792529621 7796023986 24728186012 24739831019 :=
  .leaf slice bounds.1

end Direct300.S2125
