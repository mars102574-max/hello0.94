import Direct300.Schedule

namespace Direct300.S8383

def slice : Slice := ⟨28860720549, 28864008994, 97598402203, 97610046151, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205528 := by decide +kernel

def plan : Schedule 28860720549 28864008994 97598402203 97610046151 :=
  .leaf slice bounds.1

end Direct300.S8383
