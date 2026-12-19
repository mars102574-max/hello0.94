import Direct300.Schedule

namespace Direct300.S0966

def slice : Slice := ⟨3678815199, 3682435375, 11234593161, 11246225130, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226261 := by decide +kernel

def plan : Schedule 3678815199 3682435375 11234593161 11246225130 :=
  .leaf slice bounds.1

end Direct300.S0966
