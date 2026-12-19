import Direct300.Schedule

namespace Direct300.S0969

def slice : Slice := ⟨3689675198, 3693294846, 11269489068, 11281121038, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226228 := by decide +kernel

def plan : Schedule 3689675198 3693294846 11269489068 11281121038 :=
  .leaf slice bounds.1

end Direct300.S0969
