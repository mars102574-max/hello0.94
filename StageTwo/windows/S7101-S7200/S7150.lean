import Direct300.Schedule

namespace Direct300.S7150

def slice : Slice := ⟨24792517062, 24795828118, 83241412586, 83253056534, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206941 := by decide +kernel

def plan : Schedule 24792517062 24795828118 83241412586 83253056534 :=
  .leaf slice bounds.1

end Direct300.S7150
