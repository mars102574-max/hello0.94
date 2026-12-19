import Direct300.Schedule

namespace Direct300.S2483

def slice : Slice := ⟨9039000182, 9042469965, 28897099385, 28908744396, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216862 := by decide +kernel

def plan : Schedule 9039000182 9042469965 28897099385 28908744396 :=
  .leaf slice bounds.1

end Direct300.S2483
