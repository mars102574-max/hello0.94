import Direct300.Schedule

namespace Direct300.S6278

def slice : Slice := ⟨21897300041, 21900629809, 73087888703, 73099532652, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208111 := by decide +kernel

def plan : Schedule 21897300041 21900629809 73087888703 73099532652 :=
  .leaf slice bounds.1

end Direct300.S6278
