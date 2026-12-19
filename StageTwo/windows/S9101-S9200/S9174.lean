import Direct300.Schedule

namespace Direct300.S9174

def slice : Slice := ⟨31456789926, 31460065690, 106808766183, 106820410133, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204736 := by decide +kernel

def plan : Schedule 31456789926 31460065690 106808766183 106820410133 :=
  .leaf slice bounds.1

end Direct300.S9174
