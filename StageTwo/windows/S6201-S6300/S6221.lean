import Direct300.Schedule

namespace Direct300.S6221

def slice : Slice := ⟨21707465044, 21710796132, 72424183586, 72435827535, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208193 := by decide +kernel

def plan : Schedule 21707465044 21710796132 72424183586 72435827535 :=
  .leaf slice bounds.1

end Direct300.S6221
