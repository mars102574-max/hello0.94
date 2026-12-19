import Direct300.Schedule

namespace Direct300.S0541

def slice : Slice := ⟨2120892733, 2124614366, 6291006072, 6302638041, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232603 := by decide +kernel

def plan : Schedule 2120892733 2124614366 6291006072 6302638041 :=
  .leaf slice bounds.1

end Direct300.S0541
