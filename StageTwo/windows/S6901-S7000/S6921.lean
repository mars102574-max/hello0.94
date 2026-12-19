import Direct300.Schedule

namespace Direct300.S6921

def slice : Slice := ⟨24033751955, 24037067676, 80574948170, 80586592122, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207233 := by decide +kernel

def plan : Schedule 24033751955 24037067676 80574948170 80586592122 :=
  .leaf slice bounds.1

end Direct300.S6921
