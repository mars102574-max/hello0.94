import Direct300.Schedule

namespace Direct300.S9273

def slice : Slice := ⟨31781016742, 31784291003, 107961517172, 107973161124, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204642 := by decide +kernel

def plan : Schedule 31781016742 31784291003 107961517172 107973161124 :=
  .leaf slice bounds.1

end Direct300.S9273
