import Direct300.Schedule

namespace Direct300.S4737

def slice : Slice := ⟨16735950254, 16739321259, 55144562670, 55156206618, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210688 := by decide +kernel

def plan : Schedule 16735950254 16739321259 55144562670 55156206618 :=
  .leaf slice bounds.1

end Direct300.S4737
