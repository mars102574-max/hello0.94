import Direct300.Schedule

namespace Direct300.S4679

def slice : Slice := ⟨16540378181, 16543751013, 54469213603, 54480857554, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210802 := by decide +kernel

def plan : Schedule 16540378181 16543751013 54469213603 54480857554 :=
  .leaf slice bounds.1

end Direct300.S4679
