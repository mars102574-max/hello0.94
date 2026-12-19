import Direct300.Schedule

namespace Direct300.S8782

def slice : Slice := ⟨30171495469, 30174777363, 102244338015, 102255981966, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205119 := by decide +kernel

def plan : Schedule 30171495469 30174777363 102244338015 102255981966 :=
  .leaf slice bounds.1

end Direct300.S8782
