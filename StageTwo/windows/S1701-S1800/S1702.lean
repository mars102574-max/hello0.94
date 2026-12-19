import Direct300.Schedule

namespace Direct300.S1702

def slice : Slice := ⟨6307160102, 6310690112, 19802347021, 19813992032, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220626 := by decide +kernel

def plan : Schedule 6307160102 6310690112 19802347021 19813992032 :=
  .leaf slice bounds.1

end Direct300.S1702
