import Direct300.Schedule

namespace Direct300.S0995

def slice : Slice := ⟨3783729453, 3787344596, 11571920278, 11583552247, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225947 := by decide +kernel

def plan : Schedule 3783729453 3787344596 11571920278 11583552247 :=
  .leaf slice bounds.1

end Direct300.S0995
