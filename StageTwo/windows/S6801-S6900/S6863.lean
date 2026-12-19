import Direct300.Schedule

namespace Direct300.S6863

def slice : Slice := ⟨23841404603, 23844721531, 79899599107, 79911243056, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207308 := by decide +kernel

def plan : Schedule 23841404603 23844721531 79899599107 79911243056 :=
  .leaf slice bounds.1

end Direct300.S6863
