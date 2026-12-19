import Direct300.Schedule

namespace Direct300.S1598

def slice : Slice := ⟨5939506852, 5943047116, 18591266042, 18602911050, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221267 := by decide +kernel

def plan : Schedule 5939506852 5943047116 18591266042 18602911050 :=
  .leaf slice bounds.1

end Direct300.S1598
