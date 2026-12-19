import Direct300.Schedule

namespace Direct300.S0968

def slice : Slice := ⟨3686055374, 3689675198, 11257857097, 11269489068, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226239 := by decide +kernel

def plan : Schedule 3686055374 3689675198 11257857097 11269489068 :=
  .leaf slice bounds.1

end Direct300.S0968
