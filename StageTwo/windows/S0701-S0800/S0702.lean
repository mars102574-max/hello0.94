import Direct300.Schedule

namespace Direct300.S0702

def slice : Slice := ⟨2716198093, 2719873463, 8163753181, 8175385151, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229711 := by decide +kernel

def plan : Schedule 2716198093 2719873463 8163753181 8175385151 :=
  .leaf slice bounds.1

end Direct300.S0702
