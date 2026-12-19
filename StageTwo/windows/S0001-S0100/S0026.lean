import Direct300.Schedule

namespace Direct300.S0026

def slice : Slice := ⟨117310260, 121694542, 293919642, 305615075, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 274018 := by decide +kernel

def plan : Schedule 117310260 121694542 293919642 305615075 :=
  .leaf slice bounds.1

end Direct300.S0026
