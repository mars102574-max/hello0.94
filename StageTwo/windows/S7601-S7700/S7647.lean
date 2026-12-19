import Direct300.Schedule

namespace Direct300.S7647

def slice : Slice := ⟨26435705331, 26439006799, 89028455442, 89040099389, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206342 := by decide +kernel

def plan : Schedule 26435705331 26439006799 89028455442 89040099389 :=
  .leaf slice bounds.1

end Direct300.S7647
