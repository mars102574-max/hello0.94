import Direct300.Schedule

namespace Direct300.S8722

def slice : Slice := ⟨29974552472, 29977835330, 101545701050, 101557344999, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205179 := by decide +kernel

def plan : Schedule 29974552472 29977835330 101545701050 101557344999 :=
  .leaf slice bounds.1

end Direct300.S8722
