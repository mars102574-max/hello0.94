import Direct300.Schedule

namespace Direct300.S8275

def slice : Slice := ⟨28505468866, 28508759143, 96340855669, 96352499618, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205643 := by decide +kernel

def plan : Schedule 28505468866 28508759143 96340855669 96352499618 :=
  .leaf slice bounds.1

end Direct300.S8275
