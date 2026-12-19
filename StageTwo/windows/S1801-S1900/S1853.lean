import Direct300.Schedule

namespace Direct300.S1853

def slice : Slice := ⟨6839145485, 6842661761, 21560743446, 21572388457, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219768 := by decide +kernel

def plan : Schedule 6839145485 6842661761 21560743446 21572388457 :=
  .leaf slice bounds.1

end Direct300.S1853
