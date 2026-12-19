import Direct300.Schedule

namespace Direct300.S6413

def slice : Slice := ⟨22346611904, 22349938597, 74659821873, 74671465821, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207919 := by decide +kernel

def plan : Schedule 22346611904 22349938597 74659821873 74671465821 :=
  .leaf slice bounds.1

end Direct300.S6413
