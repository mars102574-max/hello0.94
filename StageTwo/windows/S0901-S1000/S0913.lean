import Direct300.Schedule

namespace Direct300.S0913

def slice : Slice := ⟨3486688239, 3490318054, 10618098769, 10629730739, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226864 := by decide +kernel

def plan : Schedule 3486688239 3490318054 10618098769 10629730739 :=
  .leaf slice bounds.1

end Direct300.S0913
