import Direct300.Schedule

namespace Direct300.S9367

def slice : Slice := ⟨32088731491, 32092004340, 109056048418, 109067692366, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204554 := by decide +kernel

def plan : Schedule 32088731491 32092004340 109056048418 109067692366 :=
  .leaf slice bounds.1

end Direct300.S9367
