import Direct300.Schedule

namespace Direct300.S5171

def slice : Slice := ⟨18196120163, 18199478227, 60198036711, 60209680661, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209879 := by decide +kernel

def plan : Schedule 18196120163 18199478227 60198036711 60209680661 :=
  .leaf slice bounds.1

end Direct300.S5171
