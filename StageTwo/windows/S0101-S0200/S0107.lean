import Direct300.Schedule

namespace Direct300.S0107

def slice : Slice := ⟨454045565, 458089138, 1235406230, 1247054743, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 252724 := by decide +kernel

def plan : Schedule 454045565 458089138 1235406230 1247054743 :=
  .leaf slice bounds.1

end Direct300.S0107
