import Direct300.Schedule

namespace Direct300.S2951

def slice : Slice := ⟨10656387155, 10659830066, 34346963798, 34358608806, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215182 := by decide +kernel

def plan : Schedule 10656387155 10659830066 34346963798 34358608806 :=
  .leaf slice bounds.1

end Direct300.S2951
