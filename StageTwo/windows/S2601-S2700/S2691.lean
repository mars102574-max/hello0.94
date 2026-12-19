import Direct300.Schedule

namespace Direct300.S2691

def slice : Slice := ⟨9759394929, 9762852142, 31319261347, 31330906356, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216076 := by decide +kernel

def plan : Schedule 9759394929 9762852142 31319261347 31330906356 :=
  .leaf slice bounds.1

end Direct300.S2691
