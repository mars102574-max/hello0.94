import Direct300.Schedule

namespace Direct300.S8305

def slice : Slice := ⟨28604169753, 28607459519, 96690174148, 96701818100, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205611 := by decide +kernel

def plan : Schedule 28604169753 28607459519 96690174148 96701818100 :=
  .leaf slice bounds.1

end Direct300.S8305
