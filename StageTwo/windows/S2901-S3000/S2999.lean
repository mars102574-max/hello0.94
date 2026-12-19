import Direct300.Schedule

namespace Direct300.S2999

def slice : Slice := ⟨10821588209, 10825028630, 34905924253, 34917569261, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215027 := by decide +kernel

def plan : Schedule 10821588209 10825028630 34905924253 34917569261 :=
  .leaf slice bounds.1

end Direct300.S2999
