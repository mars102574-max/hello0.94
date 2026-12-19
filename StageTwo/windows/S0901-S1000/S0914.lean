import Direct300.Schedule

namespace Direct300.S0914

def slice : Slice := ⟨3490318054, 3493947682, 10629730739, 10641362711, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 226852 := by decide +kernel

def plan : Schedule 3490318054 3493947682 10629730739 10641362711 :=
  .leaf slice bounds.1

end Direct300.S0914
