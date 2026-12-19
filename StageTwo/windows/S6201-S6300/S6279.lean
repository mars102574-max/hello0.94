import Direct300.Schedule

namespace Direct300.S6279

def slice : Slice := ⟨21900629809, 21903959554, 73099532652, 73111176602, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208110 := by decide +kernel

def plan : Schedule 21900629809 21903959554 73099532652 73111176602 :=
  .leaf slice bounds.1

end Direct300.S6279
