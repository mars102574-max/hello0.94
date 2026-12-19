import Direct300.Schedule

namespace Direct300.S0175

def slice : Slice := ⟨725292601, 729234545, 2027505152, 2039153665, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 246372 := by decide +kernel

def plan : Schedule 725292601 729234545 2027505152 2039153665 :=
  .leaf slice bounds.1

end Direct300.S0175
