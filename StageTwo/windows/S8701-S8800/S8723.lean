import Direct300.Schedule

namespace Direct300.S8723

def slice : Slice := ⟨29977835330, 29981118172, 101557344999, 101568988950, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205178 := by decide +kernel

def plan : Schedule 29977835330 29981118172 101557344999 101568988950 :=
  .leaf slice bounds.1

end Direct300.S8723
