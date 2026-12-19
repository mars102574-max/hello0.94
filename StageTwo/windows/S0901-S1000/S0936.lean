import Direct300.Schedule

namespace Direct300.S0936

def slice : Slice := ⟨3570126945, 3573752504, 10885634071, 10897266039, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226598 := by decide +kernel

def plan : Schedule 3570126945 3573752504 10885634071 10897266039 :=
  .leaf slice bounds.1

end Direct300.S0936
