import Direct300.Schedule

namespace Direct300.S6516

def slice : Slice := ⟨22689143681, 22692468075, 75859148662, 75870792612, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207775 := by decide +kernel

def plan : Schedule 22689143681 22692468075 75859148662 75870792612 :=
  .leaf slice bounds.1

end Direct300.S6516
