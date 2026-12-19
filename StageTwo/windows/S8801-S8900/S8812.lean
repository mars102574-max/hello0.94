import Direct300.Schedule

namespace Direct300.S8812

def slice : Slice := ⟨30269945321, 30273226736, 102593656496, 102605300449, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205089 := by decide +kernel

def plan : Schedule 30269945321 30273226736 102593656496 102605300449 :=
  .leaf slice bounds.1

end Direct300.S8812
