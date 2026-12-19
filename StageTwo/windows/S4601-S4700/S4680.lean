import Direct300.Schedule

namespace Direct300.S4680

def slice : Slice := ⟨16543751013, 16547123813, 54480857554, 54492501502, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210800 := by decide +kernel

def plan : Schedule 16543751013 16547123813 54480857554 54492501502 :=
  .leaf slice bounds.1

end Direct300.S4680
