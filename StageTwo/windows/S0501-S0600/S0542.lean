import Direct300.Schedule

namespace Direct300.S0542

def slice : Slice := ⟨2124614366, 2128335668, 6302638041, 6314270011, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232582 := by decide +kernel

def plan : Schedule 2124614366 2128335668 6302638041 6314270011 :=
  .leaf slice bounds.1

end Direct300.S0542
