import Direct300.Schedule

namespace Direct300.S7530

def slice : Slice := ⟨26049304373, 26052608036, 87666113361, 87677757309, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206479 := by decide +kernel

def plan : Schedule 26049304373 26052608036 87666113361 87677757309 :=
  .leaf slice bounds.1

end Direct300.S7530
