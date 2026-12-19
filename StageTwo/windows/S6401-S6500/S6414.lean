import Direct300.Schedule

namespace Direct300.S6414

def slice : Slice := ⟨22349938597, 22353265268, 74671465821, 74683109773, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207917 := by decide +kernel

def plan : Schedule 22349938597 22353265268 74671465821 74683109773 :=
  .leaf slice bounds.1

end Direct300.S6414
