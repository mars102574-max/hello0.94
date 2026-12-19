import Direct300.Schedule

namespace Direct300.S4175

def slice : Slice := ⟨14836208804, 14839598935, 48600455340, 48612100349, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211884 := by decide +kernel

def plan : Schedule 14836208804 14839598935 48600455340 48612100349 :=
  .leaf slice bounds.1

end Direct300.S4175
