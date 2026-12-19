import Direct300.Schedule

namespace Direct300.S6378

def slice : Slice := ⟨22230163434, 22233490918, 74252283643, 74263927595, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207968 := by decide +kernel

def plan : Schedule 22230163434 22233490918 74252283643 74263927595 :=
  .leaf slice bounds.1

end Direct300.S6378
