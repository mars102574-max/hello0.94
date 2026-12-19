import Direct300.Schedule

namespace Direct300.S8792

def slice : Slice := ⟨30204313685, 30207595419, 102360777509, 102372421459, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205109 := by decide +kernel

def plan : Schedule 30204313685 30207595419 102360777509 102372421459 :=
  .leaf slice bounds.1

end Direct300.S8792
