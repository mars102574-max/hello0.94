import Direct300.Schedule

namespace Direct300.S8809

def slice : Slice := ⟨30260100983, 30263382445, 102558724648, 102570368597, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205092 := by decide +kernel

def plan : Schedule 30260100983 30263382445 102558724648 102570368597 :=
  .leaf slice bounds.1

end Direct300.S8809
