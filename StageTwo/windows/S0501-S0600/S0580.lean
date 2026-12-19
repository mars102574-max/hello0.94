import Direct300.Schedule

namespace Direct300.S0580

def slice : Slice := ⟨2265796397, 2269505559, 6744652887, 6756284857, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231823 := by decide +kernel

def plan : Schedule 2265796397 2269505559 6744652887 6756284857 :=
  .leaf slice bounds.1

end Direct300.S0580
