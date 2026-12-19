import Direct300.Schedule

namespace Direct300.S8565

def slice : Slice := ⟨29458942356, 29462227772, 99717600993, 99729244943, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205339 := by decide +kernel

def plan : Schedule 29458942356 29462227772 99717600993 99729244943 :=
  .leaf slice bounds.1

end Direct300.S8565
