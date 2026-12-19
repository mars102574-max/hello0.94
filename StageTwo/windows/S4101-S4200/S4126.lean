import Direct300.Schedule

namespace Direct300.S4126

def slice : Slice := ⟨14670048232, 14673440133, 48029849877, 48041494889, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211994 := by decide +kernel

def plan : Schedule 14670048232 14673440133 48029849877 48041494889 :=
  .leaf slice bounds.1

end Direct300.S4126
