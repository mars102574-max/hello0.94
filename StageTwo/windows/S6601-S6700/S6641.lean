import Direct300.Schedule

namespace Direct300.S6641

def slice : Slice := ⟨23104522554, 23107844210, 77314642338, 77326286289, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207604 := by decide +kernel

def plan : Schedule 23104522554 23107844210 77314642338 77326286289 :=
  .leaf slice bounds.1

end Direct300.S6641
