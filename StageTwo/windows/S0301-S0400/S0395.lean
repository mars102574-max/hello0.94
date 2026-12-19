import Direct300.Schedule

namespace Direct300.S0395

def slice : Slice := ⟨1573492344, 1577280556, 4592540433, 4604200696, 11660263⟩

theorem bounds : slice.Valid ∧ slice.pages = 236764 := by decide +kernel

def plan : Schedule 1573492344 1577280556 4592540433 4604200696 :=
  .leaf slice bounds.1

end Direct300.S0395
