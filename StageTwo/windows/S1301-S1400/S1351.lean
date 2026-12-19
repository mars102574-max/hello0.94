import Direct300.Schedule

namespace Direct300.S1351

def slice : Slice := ⟨5061743473, 5065311334, 15714948714, 15726593721, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222992 := by decide +kernel

def plan : Schedule 5061743473 5065311334 15714948714 15726593721 :=
  .leaf slice bounds.1

end Direct300.S1351
