import Direct300.Schedule

namespace Direct300.S6393

def slice : Slice := ⟨22280073310, 22283400454, 74426942886, 74438586835, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207947 := by decide +kernel

def plan : Schedule 22280073310 22283400454 74426942886 74438586835 :=
  .leaf slice bounds.1

end Direct300.S6393
