import Direct300.Schedule

namespace Direct300.S2970

def slice : Slice := ⟨10721793542, 10725235462, 34568218979, 34579863987, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215120 := by decide +kernel

def plan : Schedule 10721793542 10725235462 34568218979 34579863987 :=
  .leaf slice bounds.1

end Direct300.S2970
