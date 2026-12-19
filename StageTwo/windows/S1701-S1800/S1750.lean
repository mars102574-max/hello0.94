import Direct300.Schedule

namespace Direct300.S1750

def slice : Slice := ⟨6476494134, 6480019638, 20361307476, 20372952485, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220344 := by decide +kernel

def plan : Schedule 6476494134 6480019638 20361307476 20372952485 :=
  .leaf slice bounds.1

end Direct300.S1750
