import Direct300.Schedule

namespace Direct300.S1151

def slice : Slice := ⟨4345735776, 4349326335, 13386507540, 13398139509, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224410 := by decide +kernel

def plan : Schedule 4345735776 4349326335 13386507540 13398139509 :=
  .leaf slice bounds.1

end Direct300.S1151
