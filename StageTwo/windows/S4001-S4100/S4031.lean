import Direct300.Schedule

namespace Direct300.S4031

def slice : Slice := ⟨14347650480, 14351045878, 46923573980, 46935218989, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212213 := by decide +kernel

def plan : Schedule 14347650480 14351045878 46923573980 46935218989 :=
  .leaf slice bounds.1

end Direct300.S4031
