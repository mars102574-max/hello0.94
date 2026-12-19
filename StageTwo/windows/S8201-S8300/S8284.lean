import Direct300.Schedule

namespace Direct300.S8284

def slice : Slice := ⟨28535080743, 28538370866, 96445651210, 96457295159, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205633 := by decide +kernel

def plan : Schedule 28535080743 28538370866 96445651210 96457295159 :=
  .leaf slice bounds.1

end Direct300.S8284
