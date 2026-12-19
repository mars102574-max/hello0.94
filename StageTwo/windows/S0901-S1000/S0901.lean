import Direct300.Schedule

namespace Direct300.S0901

def slice : Slice := ⟨3443115756, 3446747838, 10478515135, 10490147105, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227006 := by decide +kernel

def plan : Schedule 3443115756 3446747838 10478515135 10490147105 :=
  .leaf slice bounds.1

end Direct300.S0901
