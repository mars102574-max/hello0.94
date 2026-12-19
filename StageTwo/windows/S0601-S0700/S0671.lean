import Direct300.Schedule

namespace Direct300.S0671

def slice : Slice := ⟨2602135596, 2605818906, 7803162121, 7814794090, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230207 := by decide +kernel

def plan : Schedule 2602135596 2605818906 7803162121 7814794090 :=
  .leaf slice bounds.1

end Direct300.S0671
