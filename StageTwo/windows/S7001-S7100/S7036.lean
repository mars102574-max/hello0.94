import Direct300.Schedule

namespace Direct300.S7036

def slice : Slice := ⟨24414924704, 24418238061, 81914002354, 81925646301, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207085 := by decide +kernel

def plan : Schedule 24414924704 24418238061 81914002354 81925646301 :=
  .leaf slice bounds.1

end Direct300.S7036
