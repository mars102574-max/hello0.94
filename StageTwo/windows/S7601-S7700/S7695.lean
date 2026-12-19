import Direct300.Schedule

namespace Direct300.S7695

def slice : Slice := ⟨26594154878, 26597455456, 89587365012, 89599008961, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206287 := by decide +kernel

def plan : Schedule 26594154878 26597455456 89587365012 89599008961 :=
  .leaf slice bounds.1

end Direct300.S7695
