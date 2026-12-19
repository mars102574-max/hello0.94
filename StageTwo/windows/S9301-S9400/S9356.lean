import Direct300.Schedule

namespace Direct300.S9356

def slice : Slice := ⟨32052729163, 32056002177, 108927964975, 108939608925, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204564 := by decide +kernel

def plan : Schedule 32052729163 32056002177 108927964975 108939608925 :=
  .leaf slice bounds.1

end Direct300.S9356
