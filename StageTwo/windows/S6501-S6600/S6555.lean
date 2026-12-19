import Direct300.Schedule

namespace Direct300.S6555

def slice : Slice := ⟨22818778673, 22822102206, 76313262691, 76324906638, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207721 := by decide +kernel

def plan : Schedule 22818778673 22822102206 76313262691 76324906638 :=
  .leaf slice bounds.1

end Direct300.S6555
