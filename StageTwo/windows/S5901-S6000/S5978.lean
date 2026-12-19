import Direct300.Schedule

namespace Direct300.S5978

def slice : Slice := ⟨20897310757, 20900647624, 69594703880, 69606347832, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208555 := by decide +kernel

def plan : Schedule 20897310757 20900647624 69594703880 69606347832 :=
  .leaf slice bounds.1

end Direct300.S5978
