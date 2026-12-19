import Direct300.Schedule

namespace Direct300.S4918

def slice : Slice := ⟨17345599510, 17348964968, 57252117511, 57263761462, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210342 := by decide +kernel

def plan : Schedule 17345599510 17348964968 57252117511 57263761462 :=
  .leaf slice bounds.1

end Direct300.S4918
