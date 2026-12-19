import Direct300.Schedule

namespace Direct300.S5686

def slice : Slice := ⟨19921887387, 19925231543, 66194670657, 66206314604, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209010 := by decide +kernel

def plan : Schedule 19921887387 19925231543 66194670657 66206314604 :=
  .leaf slice bounds.1

end Direct300.S5686
