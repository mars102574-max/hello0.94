import Direct300.Schedule

namespace Direct300.S1536

def slice : Slice := ⟨5719808218, 5723354948, 17869275457, 17880920465, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221671 := by decide +kernel

def plan : Schedule 5719808218 5723354948 17869275457 17880920465 :=
  .leaf slice bounds.1

end Direct300.S1536
