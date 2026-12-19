import Direct300.Schedule

namespace Direct300.S2028

def slice : Slice := ⟨7453214452, 7456716261, 23598620098, 23610265104, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 218864 := by decide +kernel

def plan : Schedule 7453214452 7456716261 23598620098 23610265104 :=
  .leaf slice bounds.1

end Direct300.S2028
