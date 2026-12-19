import Direct300.Schedule

namespace Direct300.S6962

def slice : Slice := ⟨24169679523, 24172994396, 81052350099, 81063994047, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207180 := by decide +kernel

def plan : Schedule 24169679523 24172994396 81052350099 81063994047 :=
  .leaf slice bounds.1

end Direct300.S6962
