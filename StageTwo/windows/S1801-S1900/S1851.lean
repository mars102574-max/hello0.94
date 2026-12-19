import Direct300.Schedule

namespace Direct300.S1851

def slice : Slice := ⟨6832112673, 6835629122, 21537453429, 21549098436, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219779 := by decide +kernel

def plan : Schedule 6832112673 6835629122 21537453429 21549098436 :=
  .leaf slice bounds.1

end Direct300.S1851
