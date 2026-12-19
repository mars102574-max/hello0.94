import Direct300.Schedule

namespace Direct300.S4067

def slice : Slice := ⟨14469861401, 14473255463, 47342794322, 47354439330, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212129 := by decide +kernel

def plan : Schedule 14469861401 14473255463 47342794322 47354439330 :=
  .leaf slice bounds.1

end Direct300.S4067
