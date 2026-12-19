import Direct300.Schedule

namespace Direct300.S9191

def slice : Slice := ⟨31512475835, 31515751340, 107006713321, 107018357273, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204720 := by decide +kernel

def plan : Schedule 31512475835 31515751340 107006713321 107018357273 :=
  .leaf slice bounds.1

end Direct300.S9191
