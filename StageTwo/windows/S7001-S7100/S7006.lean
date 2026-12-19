import Direct300.Schedule

namespace Direct300.S7006

def slice : Slice := ⟨24315514495, 24318828464, 81564683872, 81576327819, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207124 := by decide +kernel

def plan : Schedule 24315514495 24318828464 81564683872 81576327819 :=
  .leaf slice bounds.1

end Direct300.S7006
