import Direct300.Schedule

namespace Direct300.S2969

def slice : Slice := ⟨10718351569, 10721793542, 34556573968, 34568218979, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215124 := by decide +kernel

def plan : Schedule 10718351569 10721793542 34556573968 34568218979 :=
  .leaf slice bounds.1

end Direct300.S2969
