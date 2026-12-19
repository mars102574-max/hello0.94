import Direct300.Schedule

namespace Direct300.S4259

def slice : Slice := ⟨15120855596, 15124242745, 49578636130, 49590281140, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211697 := by decide +kernel

def plan : Schedule 15120855596 15124242745 49578636130 49590281140 :=
  .leaf slice bounds.1

end Direct300.S4259
