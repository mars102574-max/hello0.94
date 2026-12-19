import Direct300.Schedule

namespace Direct300.S0887

def slice : Slice := ⟨3392246505, 3395881275, 10315667559, 10327299531, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 227174 := by decide +kernel

def plan : Schedule 3392246505 3395881275 10315667559 10327299531 :=
  .leaf slice bounds.1

end Direct300.S0887
