import Direct300.Schedule

namespace Direct300.S6547

def slice : Slice := ⟨22792189613, 22795513323, 76220111092, 76231755043, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207732 := by decide +kernel

def plan : Schedule 22792189613 22795513323 76220111092 76231755043 :=
  .leaf slice bounds.1

end Direct300.S6547
