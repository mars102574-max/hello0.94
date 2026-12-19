import Direct300.Schedule

namespace Direct300.S8980

def slice : Slice := ⟨30821000620, 30824279381, 104549839999, 104561483948, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204923 := by decide +kernel

def plan : Schedule 30821000620 30824279381 104549839999 104561483948 :=
  .leaf slice bounds.1

end Direct300.S8980
