import Direct300.Schedule

namespace Direct300.S9147

def slice : Slice := ⟨31368338523, 31371614700, 106494379549, 106506023498, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204762 := by decide +kernel

def plan : Schedule 31368338523 31371614700 106494379549 106506023498 :=
  .leaf slice bounds.1

end Direct300.S9147
