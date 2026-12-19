import Direct300.Schedule

namespace Direct300.S4201

def slice : Slice := ⟨14924340572, 14927729773, 48903225586, 48914870595, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211826 := by decide +kernel

def plan : Schedule 14924340572 14927729773 48903225586 48914870595 :=
  .leaf slice bounds.1

end Direct300.S4201
