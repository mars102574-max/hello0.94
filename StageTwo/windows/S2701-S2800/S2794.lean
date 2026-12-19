import Direct300.Schedule

namespace Direct300.S2794

def slice : Slice := ⟨10115188063, 10118639438, 32518697317, 32530342328, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215711 := by decide +kernel

def plan : Schedule 10115188063 10118639438 32518697317 32530342328 :=
  .leaf slice bounds.1

end Direct300.S2794
