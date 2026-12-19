import Direct300.Schedule

namespace Direct300.S7186

def slice : Slice := ⟨24911702505, 24915012843, 83660594764, 83672238714, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206897 := by decide +kernel

def plan : Schedule 24911702505 24915012843 83660594764 83672238714 :=
  .leaf slice bounds.1

end Direct300.S7186
