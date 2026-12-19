import Direct300.Schedule

namespace Direct300.S7634

def slice : Slice := ⟨26392784546, 26396086257, 88877084097, 88888728048, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206357 := by decide +kernel

def plan : Schedule 26392784546 26396086257 88877084097 88888728048 :=
  .leaf slice bounds.1

end Direct300.S7634
