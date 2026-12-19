import Direct300.Schedule

namespace Direct300.S0918

def slice : Slice := ⟨3504835441, 3508464321, 10676258617, 10687890587, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226805 := by decide +kernel

def plan : Schedule 3504835441 3508464321 10676258617 10687890587 :=
  .leaf slice bounds.1

end Direct300.S0918
