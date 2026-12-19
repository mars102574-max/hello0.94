import Direct300.Schedule

namespace Direct300.S4228

def slice : Slice := ⟨15015836516, 15019224758, 49217640840, 49229285849, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211766 := by decide +kernel

def plan : Schedule 15015836516 15019224758 49217640840 49229285849 :=
  .leaf slice bounds.1

end Direct300.S4228
