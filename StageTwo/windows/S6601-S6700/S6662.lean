import Direct300.Schedule

namespace Direct300.S6662

def slice : Slice := ⟨23174272777, 23177593978, 77559165276, 77570809225, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207576 := by decide +kernel

def plan : Schedule 23174272777 23177593978 77559165276 77570809225 :=
  .leaf slice bounds.1

end Direct300.S6662
