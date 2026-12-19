import Direct300.Schedule

namespace Direct300.S6504

def slice : Slice := ⟨22649249229, 22652573888, 75719421269, 75731065216, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207792 := by decide +kernel

def plan : Schedule 22649249229 22652573888 75719421269 75731065216 :=
  .leaf slice bounds.1

end Direct300.S6504
