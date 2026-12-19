import Direct300.Schedule

namespace Direct300.S6415

def slice : Slice := ⟨22353265268, 22356591916, 74683109773, 74694753722, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207916 := by decide +kernel

def plan : Schedule 22353265268 22356591916 74683109773 74694753722 :=
  .leaf slice bounds.1

end Direct300.S6415
