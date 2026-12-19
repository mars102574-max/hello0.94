import Direct300.Schedule

namespace Direct300.S0982

def slice : Slice := ⟨3736716973, 3740334352, 11420704673, 11432336642, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226087 := by decide +kernel

def plan : Schedule 3736716973 3740334352 11420704673 11432336642 :=
  .leaf slice bounds.1

end Direct300.S0982
