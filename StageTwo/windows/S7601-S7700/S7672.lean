import Direct300.Schedule

namespace Direct300.S7672

def slice : Slice := ⟨26518236467, 26521537471, 89319554174, 89331198123, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206313 := by decide +kernel

def plan : Schedule 26518236467 26521537471 89319554174 89331198123 :=
  .leaf slice bounds.1

end Direct300.S7672
