import Direct300.Schedule

namespace Direct300.S2958

def slice : Slice := ⟨10680486436, 10683928982, 34428478863, 34440123875, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215160 := by decide +kernel

def plan : Schedule 10680486436 10683928982 34428478863 34440123875 :=
  .leaf slice bounds.1

end Direct300.S2958
