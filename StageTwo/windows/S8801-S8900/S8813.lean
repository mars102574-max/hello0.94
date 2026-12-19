import Direct300.Schedule

namespace Direct300.S8813

def slice : Slice := ⟨30273226736, 30276508134, 102605300449, 102616944397, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205088 := by decide +kernel

def plan : Schedule 30273226736 30276508134 102605300449 102616944397 :=
  .leaf slice bounds.1

end Direct300.S8813
