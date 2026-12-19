import Direct300.Schedule

namespace Direct300.S5082

def slice : Slice := ⟨17897137858, 17900498477, 59161725214, 59173369163, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210039 := by decide +kernel

def plan : Schedule 17897137858 17900498477 59161725214 59173369163 :=
  .leaf slice bounds.1

end Direct300.S5082
