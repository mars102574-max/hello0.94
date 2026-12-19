import Direct300.Schedule

namespace Direct300.S6325

def slice : Slice := ⟨22053774298, 22057102987, 73635154327, 73646798275, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208044 := by decide +kernel

def plan : Schedule 22053774298 22057102987 73635154327 73646798275 :=
  .leaf slice bounds.1

end Direct300.S6325
