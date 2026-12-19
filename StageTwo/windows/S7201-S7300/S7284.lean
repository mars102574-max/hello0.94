import Direct300.Schedule

namespace Direct300.S7284

def slice : Slice := ⟨25236021482, 25239329884, 84801701805, 84813345756, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206776 := by decide +kernel

def plan : Schedule 25236021482 25239329884 84801701805 84813345756 :=
  .leaf slice bounds.1

end Direct300.S7284
