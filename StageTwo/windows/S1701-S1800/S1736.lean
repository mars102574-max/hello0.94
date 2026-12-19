import Direct300.Schedule

namespace Direct300.S1736

def slice : Slice := ⟨6427127338, 6430654142, 20198277344, 20209922352, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220426 := by decide +kernel

def plan : Schedule 6427127338 6430654142 20198277344 20209922352 :=
  .leaf slice bounds.1

end Direct300.S1736
