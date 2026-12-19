import Direct300.Schedule

namespace Direct300.S8349

def slice : Slice := ⟨28748903374, 28752192393, 97202507925, 97214151872, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205564 := by decide +kernel

def plan : Schedule 28748903374 28752192393 97202507925 97214151872 :=
  .leaf slice bounds.1

end Direct300.S8349
