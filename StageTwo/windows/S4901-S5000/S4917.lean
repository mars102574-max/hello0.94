import Direct300.Schedule

namespace Direct300.S4917

def slice : Slice := ⟨17342234023, 17345599510, 57240473564, 57252117511, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210343 := by decide +kernel

def plan : Schedule 17342234023 17345599510 57240473564 57252117511 :=
  .leaf slice bounds.1

end Direct300.S4917
