import Direct300.Schedule

namespace Direct300.S4032

def slice : Slice := ⟨14351045878, 14354441239, 46935218989, 46946863999, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212211 := by decide +kernel

def plan : Schedule 14351045878 14354441239 46935218989 46946863999 :=
  .leaf slice bounds.1

end Direct300.S4032
