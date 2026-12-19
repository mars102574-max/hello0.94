import Direct300.Schedule

namespace Direct300.S4128

def slice : Slice := ⟨14676831997, 14680223825, 48053139896, 48064784905, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211990 := by decide +kernel

def plan : Schedule 14676831997 14680223825 48053139896 48064784905 :=
  .leaf slice bounds.1

end Direct300.S4128
