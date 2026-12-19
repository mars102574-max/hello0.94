import Direct300.Schedule

namespace Direct300.S8793

def slice : Slice := ⟨30207595419, 30210877136, 102372421459, 102384065406, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205108 := by decide +kernel

def plan : Schedule 30207595419 30210877136 102372421459 102384065406 :=
  .leaf slice bounds.1

end Direct300.S8793
