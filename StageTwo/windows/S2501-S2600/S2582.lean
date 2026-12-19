import Direct300.Schedule

namespace Direct300.S2582

def slice : Slice := ⟨9382206623, 9385670285, 30049955320, 30061600327, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216479 := by decide +kernel

def plan : Schedule 9382206623 9385670285 30049955320 30061600327 :=
  .leaf slice bounds.1

end Direct300.S2582
