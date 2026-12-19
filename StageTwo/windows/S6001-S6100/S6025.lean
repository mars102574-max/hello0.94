import Direct300.Schedule

namespace Direct300.S6025

def slice : Slice := ⟨21054117280, 21057453009, 70141969503, 70153613451, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208484 := by decide +kernel

def plan : Schedule 21054117280 21057453009 70141969503 70153613451 :=
  .leaf slice bounds.1

end Direct300.S6025
