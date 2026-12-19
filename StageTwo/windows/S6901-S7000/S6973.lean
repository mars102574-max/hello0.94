import Direct300.Schedule

namespace Direct300.S6973

def slice : Slice := ⟨24206141994, 24209456640, 81180433541, 81192077488, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207166 := by decide +kernel

def plan : Schedule 24206141994 24209456640 81180433541 81192077488 :=
  .leaf slice bounds.1

end Direct300.S6973
