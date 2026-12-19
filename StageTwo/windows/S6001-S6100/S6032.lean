import Direct300.Schedule

namespace Direct300.S6032

def slice : Slice := ⟨21077466878, 21080802439, 70223477149, 70235121100, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208473 := by decide +kernel

def plan : Schedule 21077466878 21080802439 70223477149 70235121100 :=
  .leaf slice bounds.1

end Direct300.S6032
