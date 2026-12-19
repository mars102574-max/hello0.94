import Direct300.Schedule

namespace Direct300.S4160

def slice : Slice := ⟨14785352527, 14788743197, 48425780198, 48437425207, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211917 := by decide +kernel

def plan : Schedule 14785352527 14788743197 48425780198 48437425207 :=
  .leaf slice bounds.1

end Direct300.S4160
