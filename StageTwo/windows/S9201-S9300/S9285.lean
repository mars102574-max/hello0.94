import Direct300.Schedule

namespace Direct300.S9285

def slice : Slice := ⟨31820306873, 31823580953, 108101244565, 108112888516, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204630 := by decide +kernel

def plan : Schedule 31820306873 31823580953 108101244565 108112888516 :=
  .leaf slice bounds.1

end Direct300.S9285
