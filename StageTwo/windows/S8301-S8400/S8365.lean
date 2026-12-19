import Direct300.Schedule

namespace Direct300.S8365

def slice : Slice := ⟨28801525652, 28804814400, 97388811115, 97400455061, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205547 := by decide +kernel

def plan : Schedule 28801525652 28804814400 97388811115 97400455061 :=
  .leaf slice bounds.1

end Direct300.S8365
