import Direct300.Schedule

namespace Direct300.S4884

def slice : Slice := ⟨17231156037, 17234522519, 56856223233, 56867867180, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210406 := by decide +kernel

def plan : Schedule 17231156037 17234522519 56856223233 56867867180 :=
  .leaf slice bounds.1

end Direct300.S4884
