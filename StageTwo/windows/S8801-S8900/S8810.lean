import Direct300.Schedule

namespace Direct300.S8810

def slice : Slice := ⟨30263382445, 30266663891, 102570368597, 102582012546, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205091 := by decide +kernel

def plan : Schedule 30263382445 30266663891 102570368597 102582012546 :=
  .leaf slice bounds.1

end Direct300.S8810
