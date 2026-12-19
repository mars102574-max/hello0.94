import Direct300.Schedule

namespace Direct300.S0589

def slice : Slice := ⟨2299167828, 2302874243, 6849340612, 6860972584, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 231651 := by decide +kernel

def plan : Schedule 2299167828 2302874243 6849340612 6860972584 :=
  .leaf slice bounds.1

end Direct300.S0589
