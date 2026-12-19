import Direct300.Schedule

namespace Direct300.S4827

def slice : Slice := ⟨17039216292, 17042584511, 56192518115, 56204162067, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210514 := by decide +kernel

def plan : Schedule 17039216292 17042584511 56192518115 56204162067 :=
  .leaf slice bounds.1

end Direct300.S4827
