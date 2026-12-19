import Direct300.Schedule

namespace Direct300.S6390

def slice : Slice := ⟨22270091742, 22273418954, 74392011038, 74403654987, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207951 := by decide +kernel

def plan : Schedule 22270091742 22273418954 74392011038 74403654987 :=
  .leaf slice bounds.1

end Direct300.S6390
