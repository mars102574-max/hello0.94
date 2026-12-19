import Direct300.Schedule

namespace Direct300.S1827

def slice : Slice := ⟨6747691667, 6751210218, 21257973202, 21269618209, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219910 := by decide +kernel

def plan : Schedule 6747691667 6751210218 21257973202 21269618209 :=
  .leaf slice bounds.1

end Direct300.S1827
