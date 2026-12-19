import Direct300.Schedule

namespace Direct300.S0886

def slice : Slice := ⟨3388611542, 3392246505, 10304035589, 10315667559, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227186 := by decide +kernel

def plan : Schedule 3388611542 3392246505 10304035589 10315667559 :=
  .leaf slice bounds.1

end Direct300.S0886
