import Direct300.Schedule

namespace Direct300.S1808

def slice : Slice := ⟨6680822362, 6684342599, 21036718022, 21048363031, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220015 := by decide +kernel

def plan : Schedule 6680822362 6684342599 21036718022 21048363031 :=
  .leaf slice bounds.1

end Direct300.S1808
