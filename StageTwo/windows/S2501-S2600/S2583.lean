import Direct300.Schedule

namespace Direct300.S2583

def slice : Slice := ⟨9385670285, 9389133887, 30061600327, 30073245336, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216476 := by decide +kernel

def plan : Schedule 9385670285 9389133887 30061600327 30073245336 :=
  .leaf slice bounds.1

end Direct300.S2583
