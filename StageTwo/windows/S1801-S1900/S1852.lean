import Direct300.Schedule

namespace Direct300.S1852

def slice : Slice := ⟨6835629122, 6839145485, 21549098436, 21560743446, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219773 := by decide +kernel

def plan : Schedule 6835629122 6839145485 21549098436 21560743446 :=
  .leaf slice bounds.1

end Direct300.S1852
