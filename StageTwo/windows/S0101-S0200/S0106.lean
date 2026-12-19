import Direct300.Schedule

namespace Direct300.S0106

def slice : Slice := ⟨450000000, 454045565, 1223757714, 1235406230, 11648516⟩

theorem bounds : slice.Valid ∧ slice.pages = 252848 := by decide +kernel

def plan : Schedule 450000000 454045565 1223757714 1235406230 :=
  .leaf slice bounds.1

end Direct300.S0106
