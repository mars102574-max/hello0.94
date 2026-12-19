import Direct300.Schedule

namespace Direct300.S6391

def slice : Slice := ⟨22273418954, 22276746143, 74403654987, 74415298936, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207950 := by decide +kernel

def plan : Schedule 22273418954 22276746143 74403654987 74415298936 :=
  .leaf slice bounds.1

end Direct300.S6391
