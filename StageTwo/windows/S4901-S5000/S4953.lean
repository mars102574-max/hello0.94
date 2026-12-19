import Direct300.Schedule

namespace Direct300.S4953

def slice : Slice := ⟨17463372700, 17466737110, 57659655742, 57671299690, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210276 := by decide +kernel

def plan : Schedule 17463372700 17466737110 57659655742 57671299690 :=
  .leaf slice bounds.1

end Direct300.S4953
