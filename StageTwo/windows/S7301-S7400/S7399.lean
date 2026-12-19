import Direct300.Schedule

namespace Direct300.S7399

def slice : Slice := ⟨25616359848, 25619666014, 86140755986, 86152399938, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206636 := by decide +kernel

def plan : Schedule 25616359848 25619666014 86140755986 86152399938 :=
  .leaf slice bounds.1

end Direct300.S7399
