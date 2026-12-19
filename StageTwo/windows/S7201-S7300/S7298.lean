import Direct300.Schedule

namespace Direct300.S7298

def slice : Slice := ⟨25282337323, 25285645450, 84964717098, 84976361047, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206758 := by decide +kernel

def plan : Schedule 25282337323 25285645450 84964717098 84976361047 :=
  .leaf slice bounds.1

end Direct300.S7298
