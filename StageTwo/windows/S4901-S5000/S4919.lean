import Direct300.Schedule

namespace Direct300.S4919

def slice : Slice := ⟨17348964968, 17352330395, 57263761462, 57275405409, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210340 := by decide +kernel

def plan : Schedule 17348964968 17352330395 57263761462 57275405409 :=
  .leaf slice bounds.1

end Direct300.S4919
