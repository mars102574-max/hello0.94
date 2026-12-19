import Direct300.Schedule

namespace Direct300.S9366

def slice : Slice := ⟨32085458627, 32088731491, 109044404469, 109056048418, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204554 := by decide +kernel

def plan : Schedule 32085458627 32088731491 109044404469 109056048418 :=
  .leaf slice bounds.1

end Direct300.S9366
