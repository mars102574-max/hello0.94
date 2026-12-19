import Direct300.Schedule

namespace Direct300.S6730

def slice : Slice := ⟨23400065422, 23403385162, 78350953835, 78362597783, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207484 := by decide +kernel

def plan : Schedule 23400065422 23403385162 78350953835 78362597783 :=
  .leaf slice bounds.1

end Direct300.S6730
