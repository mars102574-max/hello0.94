import Direct300.Schedule

namespace Direct300.S8592

def slice : Slice := ⟨29547642815, 29550927787, 100031987629, 100043631577, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205311 := by decide +kernel

def plan : Schedule 29547642815 29550927787 100031987629 100043631577 :=
  .leaf slice bounds.1

end Direct300.S8592
