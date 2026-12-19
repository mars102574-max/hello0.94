import Direct300.Schedule

namespace Direct300.S8191

def slice : Slice := ⟨28229024407, 28232316126, 95362763917, 95374407864, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205733 := by decide +kernel

def plan : Schedule 28229024407 28232316126 95362763917 95374407864 :=
  .leaf slice bounds.1

end Direct300.S8191
