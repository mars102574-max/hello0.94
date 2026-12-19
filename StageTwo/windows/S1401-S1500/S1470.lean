import Direct300.Schedule

namespace Direct300.S1470

def slice : Slice := ⟨5485484576, 5489038511, 17100704835, 17112349846, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222121 := by decide +kernel

def plan : Schedule 5485484576 5489038511 17100704835 17112349846 :=
  .leaf slice bounds.1

end Direct300.S1470
