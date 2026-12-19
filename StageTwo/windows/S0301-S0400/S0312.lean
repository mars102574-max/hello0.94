import Direct300.Schedule

namespace Direct300.S0312

def slice : Slice := ⟨1257285542, 1261118150, 3624738329, 3636398597, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 239538 := by decide +kernel

def plan : Schedule 1257285542 1261118150 3624738329 3636398597 :=
  .leaf slice bounds.1

end Direct300.S0312
