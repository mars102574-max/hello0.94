import Direct300.Schedule

namespace Direct300.S6737

def slice : Slice := ⟨23423303154, 23426622745, 78432461479, 78444105430, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207475 := by decide +kernel

def plan : Schedule 23423303154 23426622745 78432461479 78444105430 :=
  .leaf slice bounds.1

end Direct300.S6737
