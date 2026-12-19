import Direct300.Schedule

namespace Direct300.S5696

def slice : Slice := ⟨19955327800, 19958671700, 66311110150, 66322754099, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208994 := by decide +kernel

def plan : Schedule 19955327800 19958671700 66311110150 66322754099 :=
  .leaf slice bounds.1

end Direct300.S5696
