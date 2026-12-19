import Direct300.Schedule

namespace Direct300.S6846

def slice : Slice := ⟨23785013621, 23788330906, 79701651965, 79713295916, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207331 := by decide +kernel

def plan : Schedule 23785013621 23788330906 79701651965 79713295916 :=
  .leaf slice bounds.1

end Direct300.S6846
